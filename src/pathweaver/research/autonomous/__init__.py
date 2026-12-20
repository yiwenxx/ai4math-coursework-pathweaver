"""PathWeaver autonomous mathematical research engine (pure Python stdlib)."""
from .cli import add_research_parser, run_research_command
from .context_budget import ContextBudgetManager, SessionArchive
from .loop import AutonomousResearchRunner, configure_project_provider, init_research_project
from .providers import ProviderSlotConfig, ThreeSlotProviderRouter
from .quality_and_funnel import VerificationFunnel, assess_problem_quality, can_enter_problem_solving
from .research_log import GlobalKnowledgeStore, ResearchLogStore, RESEARCH_LOG_TYPES, stable_claim_hash
from .skills import SkillRegistry
from .stagnation import MathematicalStagnationMonitor

__all__ = [
    "AutonomousResearchRunner",
    "ContextBudgetManager",
    "GlobalKnowledgeStore",
    "MathematicalStagnationMonitor",
    "ProviderSlotConfig",
    "RESEARCH_LOG_TYPES",
    "ResearchLogStore",
    "SessionArchive",
    "SkillRegistry",
    "ThreeSlotProviderRouter",
    "VerificationFunnel",
    "add_research_parser",
    "assess_problem_quality",
    "can_enter_problem_solving",
    "configure_project_provider",
    "init_research_project",
    "run_research_command",
    "stable_claim_hash",
]
