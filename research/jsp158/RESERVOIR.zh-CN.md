# 包含型网格选择器的幂次下界

2026-12-20 · Erdős 第 160 号问题 · 构造方法的限制

[配对解码](PAIRED-SELECTORS.zh-CN.md)进一步将固定两层的六次界改为五次界，将可变层的四次界改为三次界。

## 1. 两种量词

用 $\ell n=\lfloor\log_2 n\rfloor$，约定 $\ell 0=0$。给定 $m$ 个位置，下端知道集合 $A$，上端知道集合 $B$。仅当 $A\subseteq B$ 时才作要求。两端各自查询至多 $L$ 个位置，必须至少有一端命中 $B\setminus A$。查询列表只依赖本端输入，可以重复，两端的函数可以不同。对非空底集，较短的表可以任意补长，原先的成功仍然保留。

**定理 1（固定两层）。** 当 $m=3g$，即使只要求在 $|A|=g, |B|=2g$ 时成功，也必有

$$
 g < 20480(L+1)^6(\ell(3g+1)+3)^4. \tag{1}
$$

**定理 2（可变层）。** 如果要求对一切 $|B\setminus A|>r$ 的包含对成功，那么

$$
 m-r\le261(L+1)^4(\ell(3m+1)+3)^3. \tag{2}
$$

有序网格上的选择器在两个符号构成的子网格上也必须满足 (2)。当 $r\le m/4$ 时，上式给出 $L=\Omega(m^{1/4}/(\log m)^{3/4})$。式 (1) 给出 $L=\Omega(g^{1/6}/(\log g)^{2/3})$。这些论证补充了[较早的对数下界和不要求包含时的平方根结果](SELECTOR-LOWER.zh-CN.md)。模型的区分也可参考[研究记录 27](https://github.com/555tery/quandle-orbit-series/issues/135)。

两条整数界均在本地 Lean 中验证。见 [Reservoir.polynomial](../../formal/PathWeaverFormal/Ranked/Reservoir/Main.lean) 和 [Reservoir.grid](../../formal/PathWeaverFormal/Ranked/Reservoir/Variable.lean)。下文单独给出计数证明。这里没有假定四项等差数列着色必然产生选择器。因而 (1) 和 (2) 都不能直接用作 $h(N)$ 的下界。

## 2. 在可变的位置中寻找反例

暂取一个 $n$ 元集 $U$。下端的变量是一个 $s$ 元集 $X\subseteq U$，上端的变量是要从 $U$ 删掉的集合 $Z$。差集就是 $U\setminus(X\cup Z)$，要求 $X\cap Z=\varnothing$。把下端表中不在 $U$ 或已在 $X$ 的条目去掉，得 $F(X)$。上端去掉不在 $U$ 或已在 $Z$ 的条目，得 $G(Z)$。两端都漏掉差集等价于

$$
 F(X)\subseteq Z,\qquad G(Z)\subseteq X.
$$

这里对列表用包含记号只看条目是否出现，计长度时仍算重复。用空白符将表补到 $L$ 位，全部可能的表至多 $(n+1)^L$ 张。以下只需

$$
 (n+1)^L2^L\le 2^d,\quad 4(n+1)^L\le 2^d.
$$

置 $k=2d,\ s=5d(L+1),\ z=256d^3(L+1)$，$d\ge1$。我们证明两个结论。

* 当 $n\ge s+z$，可以同时漏掉且 $|Z|\le z$。
* 当 $n\ge s+16zs$，可以同时漏掉且 $|Z|=z$。

## 3. 筛选带权表族

强制两个互不相交的集合 $P\subseteq X$，$Q\subseteq Z$。若某个 $s$ 元集 $X$ 包含 $P$、避开 $Q$、满足 $F(X)=v$，称表 $v$ 可以实现。这样 $v$ 自动避开 $P$。定义

$$
 \Phi(P,Q)=\sum_{v\ \text{可以实现}}2^{\#\{\text{表 }v\text{ 中落在 }Q\text{ 外的条目}\}} .
$$

在可实现表上按上述权重归一化抽样。形式化中用列表的重数实现加权，见 [Weight](../../formal/PathWeaverFormal/Ranked/Reservoir/Weight.lean)。只要 $|P|\le s$ 且 $|Q|\le z$，至少有一个 $X$ 可用，故 $1\le\Phi\le 2^d$。

从 $P=Q=\varnothing$ 开始，直到以下两条同时成立。

1. 对每个长度至多 $L$ 且避开 $Q$ 的表 $w$，以及任意长度至多 $k(L+1)$ 的表 $H$，以至少 $3/4$ 的概率，抽到的 $v$ 可由包含 $P\cup w$ 且避开 $Q\cup(H\setminus(P\cup w))$ 的 $X$ 实现。
2. 对每个避开 $Q$ 的至多 $s$ 元集 $T$，表 $v$ 遇到 $T$ 的概率不超过 $1/(8k)$。

若第一条失败，将 $w$ 加入 $P$ 并将 $H\setminus(P\cup w)$ 加入 $Q$。原权重超过四分之一的表消失，其余不增，故 $\Phi$ 乘以至多 $3/4$。若第二条失败，将 $T\setminus P$ 加入 $Q$。命中 $T$ 的可实现表都在新增区域有条目，权重至少减半，故 $\Phi$ 乘以至多 $1-1/(16k)$。

对整数 $a\ge2$ 有 $(1-1/a)^a\le1/2$，可由二项式展开 $(1+1/(a-1))^a$ 得到。于是两类调整至多分别发生 $4d$ 和 $16kd$ 次。为避免循环论证，预留多一步的位置。确有

$$
 (4d+1)L\le s,\qquad
 (16kd+1)s+(4d+1)k(L+1)+kL\le z.
$$

因此从任何尚未超过上述次数的状态出发，下一步后仍有可用的 $X$，用 $\Phi\ge1$ 就能继续限制次数。最终得到满足两条要求的分布，且 $|Q|+kL\le z$。见 [Quota](../../formal/PathWeaverFormal/Ranked/Reservoir/Quota.lean) 和 [Stabilize](../../formal/PathWeaverFormal/Ranked/Reservoir/Stabilize.lean)。

## 4. 逐次公开样本

独立抽 $k$ 张表 $v_1,\ldots,v_k$，记全部条目的并集为 $V$。可变层取空表 $Y$。固定两层时另从 $U\setminus P$ 独立有放回抽 $2z$ 次，记为 $Y$。固定一张避开 $Q$ 的上端候选表 $w$。给定另一个表 $H$，若没有任何一张抽到的表能由包含 $P\cup w$、避开

$$
 Q\cup((H\cup V\cup Y)\setminus(P\cup w))
$$

的 $X$ 实现，就称为失败。

若还有 $l$ 张独立的表、至多 $2z$ 个独立补入位置、$2t\le l\le k$ 且 $|H|+2t(L+1)\le k(L+1)$，则失败概率不超过 $2^{-t}$。可变层始终用零个补入位置。对 $t$ 归纳，零次显然。正次先公开第一张表 $v$。

* 若它连第 3 节第一条中的条件都不满足，这种取值的概率至多为 $1/4$。把 $v$ 的全部条目并入 $H$，原来失败蕴含删去该表后仍失败，余下的代价至多为 $2^{-(t-1)}$。
* 否则先固定一个满足条件的 $X$。它自动避开 $v=F(X)$。若失败，必有另一张表或一个补入位置遇到 $X$。对指定的其他表，命中概率至多为 $1/(8k)$，总和至多为 $1/8$。固定两层时，所有补入位置的命中概率之和至多为 $2zs/(n-|P|)\le1/8$。对每个指定的阻碍下标，公开其值，把该值的全部条目连同 $v$ 并入 $H$，再删除这两项。剩下的独立样本仍须失败。归纳给出额外因子 $2^{-(t-1)}$。

每次至多增加 $2(L+1)$ 个禁止条目，至多删两张表。合计概率至多 $(1/4+1/8+1/8)2^{-(t-1)}$。此处先固定可能造成阻碍的下标再求和，故没有将事后选出的下标当作独立抽样。见 [Pointing](../../formal/PathWeaverFormal/Ranked/Reservoir/Pointing.lean)、[Witness](../../formal/PathWeaverFormal/Ranked/Reservoir/Witness.lean) 和 [Exposure.decay](../../formal/PathWeaverFormal/Ranked/Reservoir/Exposure.lean)。

取 $t=d,H=\varnothing$，对全部 $w$ 作并集界，至少有一张失败的概率至多 $1/4$。

## 5. 补齐与代回

可变层直接取 $Z=Q\cup V$。固定两层时，$Y$ 中的重复次数等于总次数减去不同元素数。它的期望至多 $(2z)^2/(n-|P|)\le z/4$，因为每个重复都有一对相等的下标作证。因此不同元素不足 $z$ 的概率至多 $1/4$。与第 4 节合并，可固定一组对所有候选 $w$ 都成功的样本，且有足够多的补入位置。取

$$
 Q\cup V\subseteq Z\subseteq Q\cup V\cup Y,\qquad |Z|=z.
$$

两种情形的 $Z$ 都避开 $P$。见 [Distinct](../../formal/PathWeaverFormal/Ranked/Reservoir/Distinct.lean) 和 [Samples.reserve](../../formal/PathWeaverFormal/Ranked/Reservoir/Samples.lean)。

此时才计算 $w=G(Z)$。它避开 $Z$，也就避开 $Q$。由对全部候选的结论，某个 $X$ 包含 $w$ 且避开 $Z$，又有 $F(X)=v_i\subseteq Z$。这样第 2 节的两个结论都已证明。

证明 (1) 时，反设 $g$ 至少为其右端。取 $d=(L+1)(\ell(3g+1)+3)$，则 $g\ge16zs$。在 $3g$ 个位置中取 $n=g+s+z$ 个可变位置，另有 $g-s$ 个位置固定在两端集合内，$g-z$ 个固定在两端之外。下端和上端的可变部分分别为 $X$ 和 $U\setminus Z$，故总大小正好为 $g,2g$。表的数量条件由 $n\le3g$ 成立，固定两层的结论给出矛盾。见 [Window](../../formal/PathWeaverFormal/Ranked/Reservoir/Window.lean)。

证明 (2) 时取 $n=m$，$d=(L+1)(\ell(3m+1)+3)$。有 $s+z\le261d^3(L+1)$。若 (2) 失败，可变层的结论给出同时漏掉的差集，大小至少 $m-s-z>r$。把集合指示函数嵌入任意有序网格的头两个符号，就得到同样的必要条件。
