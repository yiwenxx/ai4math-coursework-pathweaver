"""Pure-stdlib 3-slot LLM provider router (`main`, `verification`, `archival`).

Supports OpenAI-compatible Chat Completions, OpenAI Responses API, Azure OpenAI, and offline mode,
with per-slot token/cache accounting, transient error backoff retries, and automatic `archival -> main`
fallback (matching Moonshine's 3-slot model separation without adding third-party dependencies).
"""
from __future__ import annotations

from collections.abc import Mapping, Sequence
from dataclasses import asdict, dataclass, field
import http.client
import json
import os
import re
import socket
import ssl
import time
from typing import Any
from urllib import error as urllib_error
from urllib import request as urllib_request
from urllib.parse import urlsplit


@dataclass(frozen=True)
class ProviderSlotConfig:
    api_style: str = "offline"  # offline | openai_compatible | openai_responses | azure_openai
    endpoint: str = ""
    model: str = ""
    api_key_env: str = "OPENAI_API_KEY"
    api_version: str = "2024-12-01-preview"
    reasoning_effort: str = ""  # "", minimal, low, medium, high, xhigh
    reasoning_summary: str = ""  # "", auto, concise, detailed
    temperature: float | None = None
    max_completion_tokens: int = 4096
    timeout_seconds: int = 120
    max_retries: int = 3
    inherit_main: bool = False

    def is_live(self) -> bool:
        return self.api_style != "offline" and bool(self.endpoint.strip()) and bool(self.model.strip())

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)

    @classmethod
    def from_dict(cls, raw: Mapping[str, Any] | None) -> "ProviderSlotConfig":
        if not isinstance(raw, Mapping):
            return cls()
        return cls(
            api_style=str(raw.get("api_style", "offline") or "offline"),
            endpoint=str(raw.get("endpoint", "") or ""),
            model=str(raw.get("model", "") or ""),
            api_key_env=str(raw.get("api_key_env", "OPENAI_API_KEY") or "OPENAI_API_KEY"),
            api_version=str(raw.get("api_version", "2024-12-01-preview") or "2024-12-01-preview"),
            reasoning_effort=str(raw.get("reasoning_effort", "") or ""),
            reasoning_summary=str(raw.get("reasoning_summary", "") or ""),
            temperature=float(raw["temperature"]) if raw.get("temperature") is not None else None,
            max_completion_tokens=max(128, int(raw.get("max_completion_tokens", 4096) or 4096)),
            timeout_seconds=max(5, int(raw.get("timeout_seconds", 120) or 120)),
            max_retries=max(0, int(raw.get("max_retries", 3) or 0)),
            inherit_main=bool(raw.get("inherit_main", False)),
        )


@dataclass
class ProviderResponse:
    slot: str
    model: str
    text: str
    tool_calls: list[dict[str, Any]] = field(default_factory=list)
    reasoning: str = ""
    usage: dict[str, int] = field(default_factory=dict)
    raw_finish_reason: str = ""


def _is_local_http(url: str) -> bool:
    parts = urlsplit(url)
    return parts.scheme == "http" and parts.hostname in {"127.0.0.1", "localhost", "::1"}


def _resolve_url(slot_cfg: ProviderSlotConfig) -> str:
    base = slot_cfg.endpoint.strip().rstrip("/")
    if slot_cfg.api_style == "azure_openai":
        if "/chat/completions" in base or "/responses" in base:
            return base
        return f"{base}/openai/deployments/{slot_cfg.model}/chat/completions?api-version={slot_cfg.api_version}"
    if slot_cfg.api_style == "openai_responses":
        return base if base.endswith("/responses") else f"{base}/responses"
    if base.endswith("/chat/completions"):
        return base
    return f"{base}/chat/completions"


def _extract_json_block(text: str) -> dict[str, Any]:
    raw = str(text or "").strip()
    if raw.startswith("{") and raw.endswith("}"):
        obj = json.loads(raw)
        if isinstance(obj, dict):
            return obj
    fenced = re.search(r"```(?:json)?\s*(\{.*?\})\s*```", raw, re.DOTALL)
    if fenced:
        obj = json.loads(fenced.group(1))
        if isinstance(obj, dict):
            return obj
    start, end = raw.find("{"), raw.rfind("}")
    if start != -1 and end > start:
        obj = json.loads(raw[start : end + 1])
        if isinstance(obj, dict):
            return obj
    raise ValueError("Model response did not contain a valid JSON object")


def _extract_usage(raw_usage: Mapping[str, Any] | None) -> dict[str, int]:
    if not isinstance(raw_usage, Mapping):
        return {"input_tokens": 0, "cached_input_tokens": 0, "output_tokens": 0, "reasoning_tokens": 0}
    in_tok = int(raw_usage.get("input_tokens") or raw_usage.get("prompt_tokens") or 0)
    out_tok = int(raw_usage.get("output_tokens") or raw_usage.get("completion_tokens") or 0)
    details_in = raw_usage.get("prompt_tokens_details") or raw_usage.get("input_tokens_details") or {}
    details_out = raw_usage.get("completion_tokens_details") or raw_usage.get("output_tokens_details") or {}
    cached = int(
        raw_usage.get("cached_input_tokens")
        or (details_in.get("cached_tokens") if isinstance(details_in, Mapping) else 0)
        or 0
    )
    reasoning = int(
        raw_usage.get("reasoning_tokens")
        or (details_out.get("reasoning_tokens") if isinstance(details_out, Mapping) else 0)
        or 0
    )
    return {
        "input_tokens": in_tok,
        "cached_input_tokens": cached,
        "output_tokens": out_tok,
        "reasoning_tokens": reasoning,
    }


def _http_post_json(
    url: str,
    body: Mapping[str, Any],
    *,
    headers: Mapping[str, str],
    timeout_seconds: int,
    max_retries: int,
) -> dict[str, Any]:
    payload = json.dumps(body, ensure_ascii=False).encode("utf-8")
    attempts = max(1, int(max_retries) + 1)
    last_exc: Exception | None = None
    for attempt in range(attempts):
        req = urllib_request.Request(url, data=payload, headers=dict(headers), method="POST")
        try:
            with urllib_request.urlopen(req, timeout=float(timeout_seconds)) as resp:
                raw = resp.read().decode("utf-8", errors="replace")
                return json.loads(raw)
        except urllib_error.HTTPError as exc:
            last_exc = exc
            if exc.code in {429, 500, 502, 503, 504} and attempt + 1 < attempts:
                time.sleep(min(8.0, 0.75 * (2 ** attempt)))
                continue
            detail = ""
            try:
                detail = exc.read().decode("utf-8", errors="replace")[:500]
            except Exception:
                pass
            raise RuntimeError(f"HTTP {exc.code} from {url}: {detail}") from None
        except (
            urllib_error.URLError,
            TimeoutError,
            socket.timeout,
            http.client.HTTPException,
            ssl.SSLError,
            ConnectionError,
            OSError,
        ) as exc:
            last_exc = exc
            if attempt + 1 < attempts:
                time.sleep(min(8.0, 0.75 * (2 ** attempt)))
                continue
            raise RuntimeError(f"Transport error talking to {url}: {type(exc).__name__}: {exc}") from None
    raise RuntimeError(f"Provider call exhausted retries: {last_exc}")


class ThreeSlotProviderRouter:
    """Manages `main`, `verification`, and `archival` model slots with usage accounting and fallback."""

    def __init__(
        self,
        *,
        main: ProviderSlotConfig | None = None,
        verification: ProviderSlotConfig | None = None,
        archival: ProviderSlotConfig | None = None,
        archival_fallback_to_main: bool = True,
    ) -> None:
        self.slots: dict[str, ProviderSlotConfig] = {
            "main": main or ProviderSlotConfig(),
            "verification": verification or ProviderSlotConfig(inherit_main=True),
            "archival": archival or ProviderSlotConfig(inherit_main=True),
        }
        self.archival_fallback_to_main = bool(archival_fallback_to_main)
        self.usage_totals: dict[str, dict[str, int]] = {
            name: {"calls": 0, "input_tokens": 0, "cached_input_tokens": 0, "output_tokens": 0, "reasoning_tokens": 0}
            for name in ("main", "verification", "archival")
        }

    def resolve_slot(self, slot: str) -> ProviderSlotConfig:
        key = slot if slot in self.slots else "main"
        cfg = self.slots[key]
        if key != "main" and (cfg.inherit_main or not cfg.is_live()):
            return self.slots["main"]
        return cfg

    def is_slot_live(self, slot: str) -> bool:
        return self.resolve_slot(slot).is_live()

    def _record_usage(self, slot: str, usage: Mapping[str, int]) -> None:
        bucket = self.usage_totals.setdefault(
            slot,
            {"calls": 0, "input_tokens": 0, "cached_input_tokens": 0, "output_tokens": 0, "reasoning_tokens": 0},
        )
        bucket["calls"] += 1
        for k in ("input_tokens", "cached_input_tokens", "output_tokens", "reasoning_tokens"):
            bucket[k] += int(usage.get(k, 0))

    def _call_slot_once(
        self,
        slot: str,
        cfg: ProviderSlotConfig,
        *,
        system_prompt: str,
        messages: Sequence[Mapping[str, Any]],
        tools: Sequence[Mapping[str, Any]] = (),
        json_schema: Mapping[str, Any] | None = None,
        schema_name: str = "structured_output",
    ) -> ProviderResponse:
        if not cfg.is_live():
            raise RuntimeError(f"Provider slot `{slot}` is offline (configure endpoint & model first).")
        url = _resolve_url(cfg)
        key = os.environ.get(cfg.api_key_env, "").strip()
        if not key:
            if _is_local_http(url):
                key = "local"
            else:
                raise RuntimeError(f"Missing API key env var `{cfg.api_key_env}` for provider slot `{slot}`.")

        headers = {"Content-Type": "application/json"}
        if cfg.api_style == "azure_openai":
            headers["api-key"] = key
        else:
            headers["Authorization"] = f"Bearer {key}"

        if cfg.api_style == "openai_responses":
            body: dict[str, Any] = {
                "model": cfg.model,
                "instructions": system_prompt,
                "input": self._format_responses_input(messages),
                "max_output_tokens": cfg.max_completion_tokens,
            }
            if cfg.reasoning_effort:
                reasoning_obj: dict[str, Any] = {"effort": cfg.reasoning_effort}
                if cfg.reasoning_summary:
                    reasoning_obj["summary"] = cfg.reasoning_summary
                body["reasoning"] = reasoning_obj
            if tools:
                body["tools"] = [
                    {
                        "type": "function",
                        "name": t["function"]["name"],
                        "description": t["function"].get("description", ""),
                        "parameters": t["function"].get("parameters", {"type": "object", "properties": {}}),
                    }
                    for t in tools
                ]
            if json_schema is not None:
                body["text"] = {
                    "format": {
                        "type": "json_schema",
                        "name": schema_name,
                        "schema": dict(json_schema),
                        "strict": True,
                    }
                }
            data = _http_post_json(url, body, headers=headers, timeout_seconds=cfg.timeout_seconds, max_retries=cfg.max_retries)
            return self._parse_responses_payload(slot, cfg.model, data)

        # OpenAI-compatible Chat Completions / Azure OpenAI
        conv: list[dict[str, Any]] = [{"role": "system", "content": system_prompt}, *[dict(m) for m in messages]]
        body = {
            "model": cfg.model,
            "messages": conv,
            "max_completion_tokens": cfg.max_completion_tokens,
            "stream": False,
        }
        if cfg.temperature is not None:
            body["temperature"] = cfg.temperature
        if cfg.reasoning_effort:
            body["reasoning_effort"] = cfg.reasoning_effort
        if tools:
            body["tools"] = list(tools)
            body["tool_choice"] = "auto"
        if json_schema is not None:
            body["response_format"] = {
                "type": "json_schema",
                "json_schema": {
                    "name": schema_name,
                    "schema": dict(json_schema),
                    "strict": True,
                },
            }
        data = _http_post_json(url, body, headers=headers, timeout_seconds=cfg.timeout_seconds, max_retries=cfg.max_retries)
        return self._parse_chat_payload(slot, cfg.model, data)

    @staticmethod
    def _format_responses_input(messages: Sequence[Mapping[str, Any]]) -> list[dict[str, Any]]:
        out: list[dict[str, Any]] = []
        for msg in messages:
            role = str(msg.get("role", "user"))
            if role == "tool":
                out.append({
                    "type": "function_call_output",
                    "call_id": str(msg.get("tool_call_id", "call")),
                    "output": str(msg.get("content", "")),
                })
            elif role == "assistant" and msg.get("tool_calls"):
                if msg.get("content"):
                    out.append({"role": "assistant", "content": str(msg["content"])})
                for tc in msg["tool_calls"]:
                    fn = tc.get("function") or {}
                    out.append({
                        "type": "function_call",
                        "call_id": str(tc.get("id", "call")),
                        "name": str(fn.get("name", "")),
                        "arguments": str(fn.get("arguments", "{}")),
                    })
            else:
                out.append({"role": role, "content": str(msg.get("content", ""))})
        return out

    def _parse_chat_payload(self, slot: str, model: str, data: Mapping[str, Any]) -> ProviderResponse:
        usage = _extract_usage(data.get("usage"))
        self._record_usage(slot, usage)
        choice = (data.get("choices") or [{}])[0]
        msg = choice.get("message") or {}
        text = str(msg.get("content") or "")
        reasoning = str(msg.get("reasoning_content") or "")
        tool_calls: list[dict[str, Any]] = []
        for tc in msg.get("tool_calls") or ():
            fn = tc.get("function") or {}
            tool_calls.append({
                "id": str(tc.get("id") or f"call_{len(tool_calls) + 1}"),
                "type": "function",
                "function": {
                    "name": str(fn.get("name") or ""),
                    "arguments": str(fn.get("arguments") or "{}"),
                },
            })
        return ProviderResponse(
            slot=slot,
            model=model,
            text=text,
            tool_calls=tool_calls,
            reasoning=reasoning,
            usage=usage,
            raw_finish_reason=str(choice.get("finish_reason") or ""),
        )

    def _parse_responses_payload(self, slot: str, model: str, data: Mapping[str, Any]) -> ProviderResponse:
        usage = _extract_usage(data.get("usage"))
        self._record_usage(slot, usage)
        texts: list[str] = []
        reasonings: list[str] = []
        tool_calls: list[dict[str, Any]] = []
        if isinstance(data.get("output_text"), str) and data["output_text"]:
            texts.append(data["output_text"])
        for item in data.get("output") or ():
            itype = item.get("type")
            if itype == "message":
                for part in item.get("content") or ():
                    if part.get("type") in {"output_text", "text"} and part.get("text"):
                        texts.append(str(part["text"]))
            elif itype == "reasoning":
                for s in item.get("summary") or ():
                    if isinstance(s, Mapping) and s.get("text"):
                        reasonings.append(str(s["text"]))
            elif itype == "function_call":
                tool_calls.append({
                    "id": str(item.get("call_id") or item.get("id") or f"call_{len(tool_calls) + 1}"),
                    "type": "function",
                    "function": {
                        "name": str(item.get("name") or ""),
                        "arguments": str(item.get("arguments") or "{}"),
                    },
                })
        return ProviderResponse(
            slot=slot,
            model=model,
            text="\n".join(dict.fromkeys(texts)).strip(),
            tool_calls=tool_calls,
            reasoning="\n".join(reasonings).strip(),
            usage=usage,
            raw_finish_reason=str(data.get("status") or ""),
        )

    def generate(
        self,
        *,
        slot: str = "main",
        system_prompt: str,
        messages: Sequence[Mapping[str, Any]],
        tools: Sequence[Mapping[str, Any]] = (),
    ) -> ProviderResponse:
        cfg = self.resolve_slot(slot)
        try:
            return self._call_slot_once(slot, cfg, system_prompt=system_prompt, messages=messages, tools=tools)
        except Exception:
            if slot == "archival" and self.archival_fallback_to_main and cfg != self.slots["main"] and self.slots["main"].is_live():
                return self._call_slot_once("main", self.slots["main"], system_prompt=system_prompt, messages=messages, tools=tools)
            raise

    def generate_structured(
        self,
        *,
        slot: str = "verification",
        system_prompt: str,
        messages: Sequence[Mapping[str, Any]],
        schema: Mapping[str, Any],
        schema_name: str = "structured_output",
    ) -> dict[str, Any]:
        cfg = self.resolve_slot(slot)
        try:
            resp = self._call_slot_once(
                slot,
                cfg,
                system_prompt=system_prompt,
                messages=messages,
                json_schema=schema,
                schema_name=schema_name,
            )
            return _extract_json_block(resp.text)
        except Exception:
            if slot == "archival" and self.archival_fallback_to_main and cfg != self.slots["main"] and self.slots["main"].is_live():
                resp = self._call_slot_once(
                    "main",
                    self.slots["main"],
                    system_prompt=system_prompt,
                    messages=messages,
                    json_schema=schema,
                    schema_name=schema_name,
                )
                return _extract_json_block(resp.text)
            raise

    def to_dict(self) -> dict[str, Any]:
        return {
            "main": self.slots["main"].to_dict(),
            "verification": self.slots["verification"].to_dict(),
            "archival": self.slots["archival"].to_dict(),
            "archival_fallback_to_main": self.archival_fallback_to_main,
        }

    @classmethod
    def from_dict(cls, raw: Mapping[str, Any] | None) -> "ThreeSlotProviderRouter":
        if not isinstance(raw, Mapping):
            return cls()
        return cls(
            main=ProviderSlotConfig.from_dict(raw.get("main")),
            verification=ProviderSlotConfig.from_dict(raw.get("verification")),
            archival=ProviderSlotConfig.from_dict(raw.get("archival")),
            archival_fallback_to_main=bool(raw.get("archival_fallback_to_main", True)),
        )
