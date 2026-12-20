# 两侧坐标选择的查询次数和标签长度

2026-12-20 · Erdős 第 160 号问题 · 构造方法的限制

后续的[带权筛选与逐次公开](RESERVOIR.zh-CN.md)将本文的固定层和可变层对数下界分别提高到 $g^{1/6-o(1)}$ 和 $m^{1/4-o(1)}$，后者要求 $r\le m/4$。

## 1. 模型和范围

令 $U$ 为 $m$ 元集，输入 $X\subseteq Y\subseteq U$。下端仅看 $X$，上端仅看 $Y$，各选至多 $L$ 个位置。只要 $|Y\setminus X|>r$，至少一端必须选中 $Y\setminus X$ 的元素。位置允许重复，知道两端值后才挑位置的做法不符合这个条件。

前两条命题研究了包含关系下两种不同的量词。一种固定两端大小，另一种要求所有相差足够大的包含对都成功。后者正是 [BlockSelector.Selects](../../formal/PathWeaverFormal/BlockSelector.lean) 限制到二元子网格的情形。[公开研究记录第 27 条](https://github.com/555tery/quandle-orbit-series/issues/135)区分了任意两集合与有包含关系的两集合，并记录了部分固定秩小实例。前两条命题和第 5 节的定理仅使用包含对。第 4 节取消包含条件，证明固定秩下查询和标签的联合开销恰为平方根阶。以下下界不等于任意四项等差数列着色的下界。要建立后一联系，还需要从任意合法着色构造查询代价可控的选择器。

## 2. 固定大小 $g,2g$ 时的一次查询障碍

**命题 1。** 对每个 $g\ge2$，在 $3g$ 个位置中，若 $|X|=g$、$|Y|=2g$ 且 $X\subset Y$，即使两侧采用不同函数，各选一个位置也不能保证命中差集。

**证明。** 改用 $A=X$ 与 $B=U\setminus Y$，两者是互不相交的 $g$ 元集。目标是在 $A\cup B$ 外选中一个元素。若某端选中自己的集合内部，可将答案换成集合外任一处，原来成功的情形都保留。因此可设答案为 $f(A)\notin A$、$h(B)\notin B$。假定对于所有这样的 $A,B$，都没有 $f(A)\in B$ 和 $h(B)\in A$ 同时成立的情形。

将 $U$ 分成三个 $g$ 元集。用 $f$ 从每个集合向包含其答案的集合画一条箭头。用 $h$ 作同样操作后把 $h$ 的箭头全部反向。六条有向边互不重复，恰好填满三点间的所有有向边。因为反向的 $h$ 边在每点入度为一，所以 $f$ 边在每点也入度为一，必构成三环。任何两个互不相交的 $g$ 元集都可补成这样的分划，故

$$
 f(A)\in B\quad\Longleftrightarrow\quad f(B)\notin A. \tag{1}
$$

固定 $A$，取 $i=f(A)$，$V=U\setminus(A\cup\{i\})$，故 $|V|=2g-1$。对每个 $v\in A$ 令 $A_v=(A\setminus\{v\})\cup\{i\}$，记 $j_v=f(A_v)$。如果 $S\subseteq V$ 有 $g$ 个元素，则由 (1) 得 $f(S)\in A$。对 $A_v,S$ 再用一次 (1)，得到

$$
 j_v\in S \quad\Longleftrightarrow\quad f(S)=v.
$$

所以每个这样的 $S$ 都恰好容纳一个带下标的 $j_v$。若两个不同下标的值落在 $V$ 内，即使它们相等，也可取一个 $S$ 将它们同时容纳，因为 $g\ge2$。若落在 $V$ 内的值至多一个，则 $|V|-1=2g-2\ge g$，可取 $S$ 完全避开。两种情形均矛盾。

见 [NestedSingleton.missed](../../formal/PathWeaverFormal/NestedSingleton.lean)。$g=1$ 时沿三点的环依次选取下一点即可，故端点条件必要。

## 3. 可变大小时的对数下界

**命题 2。** 若同一个选择器对所有差集大小超过 $r$ 的包含对都成功，那么对任意满足 $2m^L<2^d$ 的正整数 $d$ 有

$$
m\le 2\big(L+d2^L L+r\big). \tag{2}
$$

特别地，若 $4r\le m$，则 $m<2^{8(L+1)}$。该结论对每个字母表大小至少为二的有序网格同样成立，只需限制到最小的两个符号。

**证明。** 考虑大小至多 $m/2$ 的 $X$，由取补集的对称性，它们至少占全部子集的一半。记下端的查询列表为 $v$，可补齐到长 $L$。猜定 $v$ 的代价至多为 $m^L$ 种可能。先把列表上的成员关系读出，后续各轮将所有已读位置保持不变，将未读位置全部补成 $1$，得到一个含 $X$ 的集合 $Y$。

反设 (2) 不成立。令 $t=d2^L$。在前 $t$ 轮中，已读位置至多 $L+tL$ 个，因而

$$
 |Y\setminus X|\ge m/2-L-tL>r.
$$

$v$ 的所有位置已读，那里两端相同。只要猜测的 $v$ 确是下端列表，上端在 $Y$ 上的查询就必须找出至少一个新的 $0$。把上端的查询结果也读出，加入已读位置。

现在固定猜测 $v$ 并让 $X$ 为整个布尔立方体的均匀输入，暂不条件化于猜测正确。给定一次完整的读取历史，未读位仍彼此独立均匀。本轮上端查询至多 $L$ 个未读位，全为 $1$ 的分支所占比例至少为 $2^{-L}$，重复查询不会降低这个比例。这条分支可以删掉。逐轮加总，猜测正确且 $|X|\le m/2$ 的输入比例至多

$$
 (1-2^{-L})^t\le 2^{-d}.
$$

这里 $2^L$ 轮使比例至少减半，可用二项式展开证明。对全部 $v$ 求和得到严格小于 $1/2$ 的比例，矛盾。$L=0$ 时每轮都读不到新位置，结论直接成立。证明在 [SelectorLower.budget](../../formal/PathWeaverFormal/SelectorLower.lean) 中使用有限计数，按已读结果分组，再用翻转指定位的单射估计被删分支的大小。

最后若 $m\ge2^{8(L+1)}$，令 $j=\lfloor\log_2 m\rfloor$，$d=2+L(j+1)$。有 $2m^L<2^d$，且

$$
4(L+d2^L L)\le 2^{2+3L}(j+4)<2^j\le m.
$$

中间的严格不等式在 $j=8(L+1)$ 时由 $L+1\le2^L$ 即得，递增 $j$ 时右侧每步翻倍。结合 $4r\le m$ 与 (2) 矛盾。见 [SelectorLower.logarithmic](../../formal/PathWeaverFormal/SelectorLower.lean)。

这个论证需要允许上端输入的大小随已读结果而变。第 5 节用不同的论证处理固定大小。这两个论证都不排除不依赖这个选择器的[薄球壳构造](THIN-SHELL.zh-CN.md)。

## 4. 允许输入重叠时，查询和描述的联合代价

现在令 $X,Z$ 独立取遍 $U$ 的 $r$ 元及 $s$ 元子集，允许 $X\cap Z\ne\varnothing$。仍用 $Y=U\setminus Z$。要求左右两张查询表 $F(X),G(Z)$ 中至少有一个位置落在 $U\setminus(X\cup Z)$。这里的“表”是一列位置，不含输入的位值。

取 $r=s=\lfloor m/4\rfloor$。记 $K(m)$ 为满足以下条件的最小整数 $k$。

* 每侧最多查 $k$ 个位置。
* 每侧都可以从事先固定的少于 $2^k$ 张表中选一张。两侧各自只看自己的输入，公共表库不计费。

**定理 3。** 对所有 $m\ge1$ 有
$$
 \tfrac12\sqrt m<K(m)\le 19\max(4,\lceil\sqrt m\rceil).
$$
见 [CompactSelector.lower 和 upper](../../formal/PathWeaverFormal/CompactSelector.lean)。这个代价衡量两个资源中较大者。只计算查询数时，下证只给出 $\Omega(\sqrt{m/\log m})$。

### 4.1 定向下界

以下定向论证来自 [555tery 的公开研究记录第 27 条](https://github.com/555tery/quandle-orbit-series/issues/135)。保留实际可用的表数可以同时控制描述长度。设左侧表长 $L$，右侧表长 $R$，两边分别有少于 $2^d,2^e$ 张表。则
$$
 s<eL \quad\text{或}\quad r<dR. \tag{3}
$$

将每张表视作一个顶点。对每个左表 $v$ 和右表 $w$，如果存在 $X$ 满足 $F(X)=v$ 且 $w$ 上的位置全部在 $X$ 中，则连边 $v\to w$。否则连边 $w\to v$。任意 $Z$ 若包含 $v$ 的全部位置且 $G(Z)=w$，则必有 $w\to v$，因为反向的边会提供一个使两张表都失败的 $X$。

只要两侧都有顶点，若某个左点指向至少一半剩余右点，记下它并删去它指向的右点。否则按边数平均，某个右点指向超过一半剩余左点，记下它并删去它指向的左点。某侧终将清空。若右侧清空，至多 $e$ 个记下的左点指向的邻域合起来覆盖全体右点。若 $s\ge eL$，可取 $Z$ 容纳这些左表中的全部位置。此时 $G(Z)$ 与上述覆盖矛盾。左侧清空时同理。取 $d=e=k$ 和 $L,R\le k$ 得下界。若只知道表长，把所有至多 $L$ 个查询补齐为 $L$ 个，至多有 $m^L$ 种，右侧亦同，得单独的查询下界。见 [UniversalSelector.labels、product、tolerant](../../formal/PathWeaverFormal/UniversalSelector.lean)。

### 4.2 短标签构造

用双侧分桶的思想，参见 [Arifuddin 与 Davis 的分块构造](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ruzsa-uniform-progressions/erdos-160/colouring.md)。这里用随机定向控制桶名长度，并将表在桶内的序号也计入描述。

取整数 $t\ge4$ 使 $m\le t^2$。写 $H=2^{4t}$、$L=12t$，$r=\lfloor m/4\rfloor$。需要 $H$ 个桶，每桶放
$$
 z=\left(\left\lfloor\frac{m^L}{(m-r)^L}\right\rfloor+1\right)(m+1)
$$
张长为 $L$ 的表。对所有 $r$ 元集 $X$ 同时要求

1. 每桶都有一张表的所有位置均在 $X$ 外。
2. 含有某张表全部落在 $X$ 内的桶少于 $t$ 个，称这些桶为 $X$ 的危险桶。

先给一个桶独立均匀抽取 $z$ 张表，每张表的每个位置都从 $U$ 中等概率有放回地取出。固定 $X$，单表避开它的概率为 $a=((m-r)/m)^L$。每 $\lfloor1/a\rfloor+1$ 张都未避开的概率至多 $1/2$，所以对 $2^m$ 个可能的子集作并集估计，一个桶满足第一项的概率至少 $1/2$。将抽样限制到这种合格桶后，对固定 $X$，桶危险的概率至多 $2z(r/m)^L$。由 $m+1\le 2^{2t}$ 和 $m-r\ge2r$ 有
$$
 2^{2t} H\cdot 4(m+1)r^L\le (m-r)^L,\qquad
 H\cdot 2z(r/m)^L\le 2^{-2t}.
$$
独立取 $H$ 个合格桶，固定 $X$ 有至少 $t$ 个危险桶的概率至多 $2^{-2t^2}$。因 $m\le t^2$，并集估计给出所需公共表库。[FiniteTables.sizedTables](../../formal/PathWeaverFormal/FiniteTables.lean) 用计数实现上述条件抽样。

再取一个 $H$ 行 $H$ 列的零一矩阵，使任给至多 $t$ 列都有一行在这些列全为 $1$，任给至多 $t$ 行都有一列在这些行全为 $0$。独立等概率填表，固定一组列，缺少这样的行的概率至多
$$
 (1-2^{-t})^{H}\le 2^{-2^{3t}}.
$$
补齐至 $t$ 个可重复的下标，两个方向合计至多 $2H^t$ 种要求。由于 $1+4t^2<2^{3t}$，矩阵存在。见 [CompactOrientation.exists_matrix](../../formal/PathWeaverFormal/CompactOrientation.lean)。

左端选一行 $i$，使它在 $X$ 的危险桶所对应的列全为 $1$，并从第 $i$ 桶取一张避开 $X$ 的表。右端选一列 $j$，使它在 $Z$ 的危险桶所对应的行全为 $0$，再从第 $j$ 桶取一张避开 $Z$ 的表。若两张表都失败，左表必全落在 $Z$ 中，右表必全落在 $X$ 中。于是矩阵第 $(i,j)$ 项同时为 $0$ 和 $1$，矛盾。最后
$$
 Hz \le 2^{4t}2^{12t+1}2^{2t}<2^{19t}.
$$
表长为 $12t$，定理得证。

包含型选择器只需处理 $X\cap Z=\varnothing$。若该条件不可删去，定向论证里得到的 $X$ 和 $Z$ 就未必可同时使用。这个差别也解释了为何定理 3 不能直接充当第 2 节的推广。

## 5. 固定两个大小时的对数下界

**定理 4。** 设 $|U|=3g$。两端分别看到大小为 $g,2g$ 的 $X,Y$，各给长为 $L$ 的位置表。若对所有 $X\subset Y$，至少一张表中有位置在 $Y\setminus X$，则
$$
 g<2^{131072(L+1)}.
$$
[Ranked.missed 和 Ranked.logarithmic](../../formal/PathWeaverFormal/Ranked/Main.lean) 分别是反例存在和查询下界的整数形式。定理 4 对所有固定的查询次数都给出限制。常数很松，小规模时命题 1 更有用。

以下假设相反。记 $p=\lfloor(\log_2 g)/128\rfloor$，$s=2^p$，$n=2g+s$，有
$$
 p\ge1024(L+1),\qquad s^{128}\le g,\qquad 3g+2\le s^{256}.
$$
任取 $n$ 个位置作为内部位置。两端的集合都将放在内部。我们先固定下端的整张表，再决定从内部删掉哪些 $s$ 个位置来得到 $Y$，最后在许多给出该下端表的输入中找一个 $X$。

### 5.1 取一个稠密族并固定少量坐标

把内部位置的子集写成布尔向量。所有重量为 $g$ 的向量中，必有一个族 $A$ 的下端表完全相同，且
$$
 |A|\ge {n\choose g}(3g)^{-L}\ge 2^{n-d},\qquad d=512p(L+1).
$$
事实上中心层大小至少为 $2^n/(n+1)$。从第 $g$ 层到中心层每步比值至多 $(g+s)/g$，共至多 $s$ 步，由 $2s^2\le g$ 有 $(1+s/g)^s\le2$。后式可用归纳 $(1+s/g)^j\le1+j/s$，$0\le j\le s$。再用 $2(n+1)(3g)^L\le2^d$。见 [Weight](../../formal/PathWeaverFormal/Ranked/Weight.lean)。

令 $t=32(L+1)$，$q=34(L+1)$，$D=2^{q+1}$。我们能在某些坐标 $C$ 上固定取值 $x$，得到非空的 $F\subseteq A$，满足
$$
 |C|\le s-L,\qquad 2^{|C|}|F|\ge|A|,
$$
且每个至多 $q$ 个坐标上的指定取值，只要和 $C$ 上取值不冲突，就有至少 $|F|/D$ 个成员实现它。

为证此事，开始取 $F=A$、$C=\varnothing$。若所求条件不成立，删除和 $C$ 重复的指定位置，设还剩 $j\le q$ 个。有一种赋值占比小于 $2^{-j-1}$，故另有一种占比至少 $2^{-j}(1+1/D)$。固定后一种赋值，将 $j$ 个坐标加入 $C$，使 $2^{|C|}|F|$ 至少乘 $1+1/D$。它始终不超过 $2^n$，因此不可能连续 $(D+1)(d+1)$ 次，因为 $(1+1/D)^{D+1}\ge2$。这样至多固定 $(D+1)(d+1)q\le s-L$ 个位置。详见 [Face.regularize](../../formal/PathWeaverFormal/Ranked/Face.lean)。

### 5.2 随机加零约束

设 $E\subseteq\{0,1\}^n$，$Q_0$ 是一组保留位置。对有序位置表 $w$ 记 $E_w$ 为在 $w$ 上全为零的成员。设对每个长至多 $t$ 且不碰 $Q_0$ 的 $w$，都有
$$
 |E_w|\ge2^{n-4s}. \tag{4}
$$
从 $n$ 个位置独立均匀抽 $l\le s$ 次得到 $w$。取 $K=s^{16}$。我们证明
$$
 \Pr(w\text{ 不碰 }Q_0,\ E_w=\varnothing)\le K^{-t}. \tag{5}
$$

写 $W=2s$，$H=s^{32}$，以及
$$
 c_E(u)=\sum_{x\in E}\prod_{i\in u}(-1)^{x_i}.
$$
乘积计入重复位置。若 $E_w=\varnothing$，则
$$
 0=2^l|E_w|=\sum_{J\subseteq\{1,\ldots,l\}}c_E(w_J).
$$
其中 $w_J$ 按原次序保留指定下标。空下标项为 $|E|$，所以必有非空 $J$ 满足 $W^{|J|}|c_E(w_J)|\ge|E|$。否则所有非空项的绝对值之和小于 $|E|((1+1/W)^l-1)\le|E|$。见 [Parity.detects](../../formal/PathWeaverFormal/Ranked/Parity.lean)。

对固定的 $j=|J|\ge1$，令 $u=w_J$。只要 $|E|\ge2^{n-4s}$，就有
$$
 \Pr(W^j|c_E(u)|\ge |E|)\le(2WK)^{-j}. \tag{6}
$$
为此写 $R(x,y)=\sum_i(-1)^{x_i+y_i}$。由各次抽样独立，
$$
 \mathbb E_u c_E(u)^2=\sum_{x,y\in E}(R(x,y)/n)^j.
$$
对固定 $x$，均匀取全立方体上的 $y$，$R(x,y)$ 是 $n$ 个独立均匀符号之和。展开偶次矩后只有每个下标出现偶数次的项保留，将 $2s$ 个因子配对，得 $\mathbb E_y R(x,y)^{2s}\le(4sn)^s$。因此
$$
 \sum_{y\in E}(H|R(x,y)|/n)^{2s}
 \le 2^n(4sH^2/n)^s\le|E|
$$
因为 $64sH^2\le n$。对 $a\ge0$ 有 $a^j\le1+a^{2s}$，故 $\mathbb E c_E(u)^2\le2H^{-j}|E|^2$。用二次矩和 $2(2WK)W^2\le H$ 得 (6)。[Bias.few_biased](../../formal/PathWeaverFormal/Ranked/Bias.lean) 用已证明的符号矩递推完成同一估计。

现对 $t$ 归纳证明 (5)。$t=0$ 显然。对每组非空下标 $J$，若相应子表 $u$ 满足 (6) 的事件且避开了 $Q_0$，就固定 $u$，将 $E$ 换成 $E_u$。若 $j<t$，新族满足剩余 $t-j$ 个零约束的 (4)。其余的 $l-j$ 次抽样仍然独立均匀，要使 $E_w$ 空且不碰保留位置，条件概率由归纳至多为 $K^{-(t-j)}$。若 $j\ge t$ 用上界 $1$。所以失败概率至多
$$
 \sum_{j=1}^l {l\choose j}(2WK)^{-j}K^{-\max(t-j,0)}
 \le K^{-t}((1+1/(2W))^l-1)\le K^{-t}.
$$
这里使用固定下标的概率求和，未将事后挑出的子表当作独立样本。见 [Words](../../formal/PathWeaverFormal/Ranked/Words.lean) 和 [Avoid.avoidance](../../formal/PathWeaverFormal/Ranked/Avoid.lean)。

### 5.3 同时容纳两个答案

令 $V$ 为固定下端表落在内部的各位置。对 $V$ 上尚未指定的位任选值，以 $x$ 记所得赋值。记 $B_0$ 为 $C\cup V$ 中指定为零的全部位置。它的大小不超过 $s$。还要从内部抽取 $l=s-|B_0|$ 个位置，和 $B_0$ 合在一起从内部删除。

枚举一切长至多 $L$ 且不碰 $B_0$ 的内部查询表 $Q$。可用空白符补齐，总数至多 $(n+1)^L$。相应取
$$
 E(Q)=\{z\in F:z|_V=x|_V,\ z_i=1\ (i\in Q)\},\qquad Q_0=Q\cup C\cup V.
$$
这些指定值相容。再加至多 $t$ 个避开 $Q_0$ 的零约束，总共指定的新位置至多 $2L+t\le q$。因此由 5.1，所得族的大小至少是 $|F|/D\ge 2^{n-d-|C|-q-1}\ge 2^{n-4s}$。

随机补齐表 $w$。由 (5) 对所有 $Q$ 的失败概率求和，至多为 $(n+1)^L/K^t\le1/4$。重复抽到同一位置或抽到 $C\cup V$ 的概率合计至多 $l(l+|C\cup V|)/n\le1/4$。可固定一张不会发生这些失败的表。令 $B=B_0\cup w$，取内部除去 $B$ 后的 $2g$ 个位置为 $Y$。

现在才读出 $Y$ 的上端表，删掉其中不属于 $Y$ 的条目，得到前面枚举的一张 $Q$。有 $Q\cap B=\varnothing$ 且 $w$ 避开 $C\cup V$，于是 $E(Q)_w$ 非空。任取其中一员作为 $X$。则 $|X|=g$，$X\subseteq Y$，上端表落在 $Y$ 内的答案全在 $X$ 中。下端表落在 $Y$ 内的位置属于 $V\setminus B$，也全在 $X$ 中。两端都漏掉差集，得到矛盾。见 [Padding.fill](../../formal/PathWeaverFormal/Ranked/Padding.lean)、[Bridge.bridge](../../formal/PathWeaverFormal/Ranked/Bridge.lean)、[参数核算](../../formal/PathWeaverFormal/Ranked/Budget.lean)和[集合编码](../../formal/PathWeaverFormal/Ranked/Lists.lean)。

定理 4 仍只限制选择器。即使固定秩下的最优查询次数最终能够求出，也还需要从任意四项着色到选择器的归约，才可能把这个结论用作原题的下界。
