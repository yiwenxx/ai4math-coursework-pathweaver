# Erdős 第 160 号问题的多尺度着色与全局约束

2026-12-19 · JSP-000158 · 研究手稿

> 本文保留平移取余和容错选择器路线。另见 [Arifuddin 和 Davis 的四项构造](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ruzsa-uniform-progressions/erdos-160/colouring.md)及[本仓库更强的整数格薄球壳证明](THIN-SHELL.zh-CN.md)。

## 1. 结论和问题的两种表述

把 $[N]=\{0,\ldots,N-1\}$ 涂色，使每条正公差四项等差数列至少有三色。最少颜色数记作 $h(N)$。以下对数底数可固定为 $2$。本文给出

$$
\boxed{\log h(N)=O\!\left((\log N)^{14/15}(1+\log\log N)^3\right)}.
$$

[本地 Lean 定理](../../formal/PathWeaverFormal/MultiscaleGrowth.lean)的精确形式如下。令 $\ell(x)=\lfloor\log_2 x\rfloor$，则对 $N\ge2$，

$$
\ell(h(N))^{15}\le (2^{25}2^{14})^{15}\ell(N)^{14}(\ell(\ell(N))+2)^{45}.
$$

右端开十五次方，左端从整数对数恢复为实数对数至多损失 $1$。这个上界比 $O(\log N/\log\log N)$ 小一个趋于零的因子，因为 $(\log\log N)^4/(\log N)^{1/15}\to0$。它推出 $\gamma=0$。尚未得到与下界匹配的增长阶。

### 原题

[Erdős 1989 年原文，第 143 页](https://combinatorica.hu/~p_erdos/1989-35.pdf#page=12)询问他和 Freud 提出的分组问题。把 $1,\ldots,N$ 分为 $r$ 个非空组，多大的 $r$ 仍能保证某两个不同组的并里出现四项等差数列？

平移后可用 $[N]$。当 $2\le r\le N$ 时，没有这两个组，等价于每条四项等差数列至少有三色。单色数列也落在某两个不同组的并内。最小合法着色必用完所有颜色，否则可去掉空颜色。再把非单点组逐一拆分，合法性保持。因此有保证当且仅当 $r<h(N)$。当 $N\ge4$ 时，$3\le h(N)\le N$，原题最大组数恰为 $h(N)-1$。小于 $4$ 时没有所求数列，不套用这个最大值公式。见 [PairConflict.original_threshold](../../formal/PathWeaverFormal/PairConflict.lean)。

### 来源

分块和双侧选择的出发点来自 Cinna Davis 的 [Ruzsa 项目](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/)及其[公开证明](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ruzsa-uniform-progressions/coloring.md)，项目记载了 OpenAI Codex 和 Claude 的贡献。四项特化和原有的 $\gamma=0$ 推导另见[前稿](GAMMA.zh-CN.md)。下面独立给出所需引理，再用多个平移余数、模三的商和允许舍入误差的查询处理大进制。这里区分来源与本稿推导，不主张首创性。下界的独立证明见第 7 节及其引用的本地手稿。

## 2. 能看出总量变化的双侧选择

固定正整数 $m,J,D$。输入是向量 $A\in\{0,\ldots,J\}^m$，记 $|A|=\sum_i A_i$，$U=mJ$，$M=(J+1)^m$。每个向量展开为集合

$$
S_A=\{(i,z):1\le i\le m,\ 1\le z\le A_i\}\subseteq [m]\times[J],
$$

这里坐标从 $1$ 编号。集合有 $|A|$ 个元素。下述引理不要求两个向量可比。

**引理 1。** 取正整数 $l,t,d,G,h$，置 $K=(t^2+1)^{t+1}$，假设

$$
2M\le 2^d,\quad M<G^t,\quad U<2^hD,\quad
4dGK b^l\le (b+D)^l\quad(0\le b\le U-D).
$$

可对每个 $A$ 固定一列 $T(A)$，长 $4hl$，条目是允许重复的坐标。若

$$
B_i\le A_i+1\qquad (i\in T(A)\cup T(B)),
$$

则 $|B|<|A|+m+2D$。

**证明的第一步，抽样表。** 固定一个切分值 $b$。对任一至多 $M$ 个集合的给定族，称大小至少 $b+D$ 的输入为大，至多 $b$ 的为小。所有有序、可重复、长 $l$ 的样本共 $X=U^l$ 个。一个样本命中集合是指每个条目都在集合中。大集合有至少 $Y=(b+D)^l$ 个命中样本，小集合至多有 $Z=b^l$ 个。

从全部样本中独立均匀抽取 $d(\lfloor X/Y\rfloor+1)$ 次形成一张表。令 $q=\lfloor X/Y\rfloor+1$。每 $q$ 次漏掉给定大集合的概率至多 $1/2$，因为 $qY\ge X$ 且 $2(X-Y)^q\le X^q$。最后一个不等式可由 $(X-Y+Y)^q\ge (X-Y)^q+qY(X-Y)^{q-1}$ 得出。一次并集估计说明至少半数的表同时命中每个大集合。只从这些好表中独立抽取 $K$ 张，每张用一个不同的标签编号。给定小集合被一张好表命中的概率至多为

$$
2dqZ/X\le4dZ/Y\le 1/(GK).
$$

因此它被至少 $t$ 张表命中的概率至多 $K^t/(GK)^t=G^{-t}$。由 $M<G^t$，可以固定全部表，使大集合每表都命中，小集合被命中的表数均小于 $t$。这一段在 [FiniteTables.tables](../../formal/PathWeaverFormal/FiniteTables.lean) 中按整数计数实现。

**第二步，标签的定向。** 每张表的标签为 $(a,L)$，其中符号 $a$ 及长 $t$ 的列表 $L$ 都用同一个 $t^2+1$ 元字母表。规定 $(a,L)$ 指向 $(b,Q)$ 当且仅当 $b\in L$ 且 $a\notin Q$。两标签不能互相指向。给定至多 $t$ 个标签，选一个未出现在它们所有列表中的符号，再把它们的首符号列成表并补齐，所得标签指向每个给定标签。空集的情形任选。

**第三步，一个切分值。** 对原集合族和补集族分别构造好表。前者的切分值为 $b$，后者为 $U-b-D$。给定 $|A|\le b$，令 $u(A)$ 指向原族中所有命中 $S_A$ 的表标签。给定 $|B|\ge b+D$，令 $v(B)$ 指向补集族中所有命中 $S_B^c$ 的表标签。由前两步两种标签均可选出。

* 左端 $A$ 从补集族编号 $u(A)$ 的表取一条完全在 $S_A^c$ 中的样本。
* 右端 $B$ 从原族编号 $v(B)$ 的表取一条完全在 $S_B$ 中的样本。

若两个样本都没有探到 $S_B\setminus S_A$，左样本完全落在 $S_B^c$ 中，右样本完全落在 $S_A$ 中。这要求 $v(B)$ 与 $u(A)$ 互相指向，矛盾。这里左右各端均只看自己的输入。选择可预先固定，非适用情形用任意样本补齐。

**第四步，二分查找和舍入容差。** 对所有适用的 $b=jD$ 完成第三步。若 $|B|\ge|A|+2D$，则

$$
x=\lceil |A|/D\rceil < y=\lfloor |B|/D\rfloor<2^h .
$$

在整数 $[0,2^h)$ 的平衡二分树中，搜索 $x,y$ 的路径有一个共同的分界 $j$ 满足 $x\le j<y$。这里每次取左半段的最大值为分界。这个 $j$ 满足 $|A|\le jD$ 和 $|B|\ge(j+1)D$。每个向量只需记录向上取整路径的左样本和向下取整路径的右样本，投影到块坐标，共 $2hl$ 项。由第三步，若在两份记录上都没有 $B_i>A_i$，则 $|B|<|A|+2D$。

最后对每个 $A$ 同时记录 $A$ 与 $A_i^+=\min(J,A_i+1)$ 的两条路径。比较 $A^+$ 和 $B$，若选中处 $B_i\le A_i+1$，就有 $|B|<|A^+|+2D\le|A|+m+2D$。引理得证。见 [GridSelection.tolerantGrid](../../formal/PathWeaverFormal/GridSelection.lean)。

## 3. 数位、稀疏编码与平移取余

取奇进制 $p\ge3$，把 $[N]$ 的整数写成 $W$ 位，$N\le p^W$，可补前导零。

### 3.1 排除进位与非镜像模式

以下独立论证使用至多 $144$ 个标签。每位 $z$ 记录

$$
z\bmod4,\quad \lfloor4z/p\rfloor,\quad
\lfloor\log_2(z+1)\rfloor\bmod3,\quad
\lfloor\log_2(p-z)\rfloor\bmod3.
$$

另记全体数位的平方和。证明若一条非常值四项等差数列只有至多两色，则必为 ABBA，且各数位都是整数等差数列。这里和下文的完整颜色都包含上述信息。

**有三项同色。** 设其位置为 $i<j<l$，三项当前数位为 $x,y,z$。在最低位有 $(l-j)(y-x)\equiv(j-i)(z-y)\pmod p$。因同标签数位相差小于 $p/4$，两边之差的绝对值小于 $3p/4$，所以是等式。原等式减去数位等式再除以 $p$，便可逐位重复。三项数位向量因而严格共线且中项是其余两项的严格凸组合。两端对应不同整数，平方范数的严格凸性与三者能量相等冲突。

**两对同色。** 记四项当前数位为 $a,b,c,d$。由两个中点同余式，

$$
a+c-2b=up,\qquad b+d-2c=vp,\qquad u,v\in\{-1,0,1\}.
$$

* ABAB 时，两个左端都是偶数，故 $u=v=0$。
* ABBA 时，两左端模 $4$ 相同，因 $p$ 为奇数得到 $u=v$。相加得到 $a+d-b-c=2up$，绝对值小于 $2p$，故二者为零。
* AABB 时，两左端之和被 $4$ 整除，故 $u=-v$。若非零，可将四个数位同时替换为 $p-1-z$ 使 $u=1$，反射后两端距离标签互换，同色对仍具有相同距离标签。令 $\delta=p+b-c=b+(p-c)>0$。于是 $a=b+\delta,d=c-\delta$。取 $w=\max(b+1,p-c)$，则 $w\le\delta\le2w$。若最大值来自第一项，就比较 $a+1$ 和 $b+1$，否则比较 $p-d$ 和 $p-c$。较大值与较小值之比在 $[2,3]$ 内，二进对数的整数部分相差一或二，模 $3$ 的标签不同，矛盾。

所以每位均有 $u=v=0$。和三项情形一样，可将两个中点等式传给高位。全体数位向量遂为 $v_0+jh$，$h\ne0$。平方范数是二次项系数为 $\|h\|^2>0$ 的二次多项式。两个不同位置等值时，位置之和唯一，故两对只能是 $(0,3),(1,2)$。

这证明了下文需要的数位性质。Lean 使用更省颜色的八标签引理 [DigitPalette.of_affine_mirror_free](../../formal/PathWeaverFormal/DigitPalette.lean)，下文的精确常数按八标签计算。用上面的 $144$ 标签也得到相同渐近阶。

### 3.2 稀疏差异

长 $W$、字母表大小 $q$ 的词有一种编码 $C_{q,r}$，其值数至多 $(Wq)^r+1$，同码的两个不同词必须相差超过 $r$ 个位置。把相差 $1$ 至 $r$ 个位置的词连边，每个邻居都可以用 $r$ 个位置和替换符号描述，不足时重复同一处更改。最大度至多 $(Wq)^r$，贪心着色即可。半径零时无需连边。见 [BlockSelector.sparseWords](../../formal/PathWeaverFormal/BlockSelector.lean)。

每个数记录整词编码 $C_{p,R}$。若有至多两色的数列，把其四行数位记为 $a,b,c,d$。按 3.1 它们逐列等差，且外侧两行同色、内侧两行同色。令 $v_j=|b_j-c_j|$。内侧两行不同，故超过 $R$ 个 $v_j$ 为正。

### 3.3 选一个尺度

假设 $p\le2^s+1$，则 $3v_j=|a_j-d_j|\le p-1$，特别地 $v_j<2^s$。给定 $s T\le R$，从 $w=2^{s-1}$ 往下扫描到 $1$。在计入当前区间之前，若已有至多 $R$ 个步长，且当前区间总是至多再加入 $T$ 个，则归纳可得至多 $sT\le R$ 个正步长，矛盾。因此存在 $w=2^z$，$0\le z<s$，使得

$$
\#\{j:v_j\ge2w\}\le R,\qquad
\#\{j:w\le v_j<2w\}>T.
$$

下文把前一类称为例外，后一类称为中等步长。允许例外步长在取余后变为零。

### 3.4 让取余保持等差关系

取 $k$ 个偏移量，$0\le i<k$，令

$$
B=16kw,\quad o_i=(16i+8)w,\quad
Q_i(x)=\lfloor(x+o_i)/B\rfloor,\quad Y_i(x)=(x+o_i)\bmod B.
$$

对每个数和每个尺度单独选择一个偏移量。对数位 $x$，只有当 $(\lfloor x/(16w)\rfloor+i)\bmod k=k-1$ 才标记这个位置。每个位置恰对一个 $i$ 被标记。给定 $W<k(H+1)$，可以选到标记数不超过 $H$ 的 $i$，固定一个确定的选择。未标记位置满足 $8w\le Y_i(x)<B-8w$，直接将 $x$ 除以 $16w$ 即得。

每个数在此尺度记录所选 $i$ 和三元词 $(Q_i(x_j)\bmod3)_j$ 的编码 $C_{3,R+H}$。外侧 $a,d$ 同色，给出相同的 $i$。除 $a$ 的标记位置与例外外，$|a_j-d_j|<6w$，所以两端的商相同。至多 $R+H$ 处可能不同，稀疏编码相等迫使所有商模 $3$ 一致。

固定一列，暂略下标。因 $Q_i(a)\equiv Q_i(d)\pmod3$，两商的三等分点均为整数。另一方面

$$
b+o_i=\tfrac{2(a+o_i)+(d+o_i)}3,\qquad
c+o_i=\tfrac{(a+o_i)+2(d+o_i)}3 .
$$

两端余数按相同比例插值后仍在 $[0,B)$，所以插值恰是内侧余数。这给出四个余数的整数等差关系，包括所有例外位置。当 $v_j<2w$ 时，两个外端点距离小于 $6w<B$，商相差至多一，又模 $3$ 相同，所以商相等，余数的步长绝对值恰为 $v_j$。

整个证明只用了外侧选出的偏移量。内侧可以选出不同的偏移量，因此下一节对所有 $k$ 个偏移量记录能量信息。见 [ResidueBins](../../formal/PathWeaverFormal/ResidueBins.lean)。

## 4. 舍入能量与选中块

把 $W=mn$ 位分成 $m$ 块，每块长 $n$，令 $J=n(16k)^2$。对每个尺度及每个偏移量，将每个数位替换成 $Y_i(x)$。在任意块的余数向量 $y$ 上定义

$$
A(y)=\lfloor\|y\|^2/w^2\rfloor,\qquad
q=\lfloor w/(2n)\rfloor+1,\qquad
C(y)=(\lfloor y_j/q\rfloor)_j.
$$

每块能量在 $0$ 到 $J$ 之间。每个粗略数位的字母表大小至多 $32kn$，因为 $B\le32knq$。记录所有块的能量向量，以及按引理 1 所选块的 $C(y)$，保持列表顺序。两数同色时，各组能量向量相同，因而选中同一批块，相应的粗略记录也相同。

在 3.3 和 3.4 选出的尺度与偏移量上，用 $E,F$ 分别表示内侧和外侧共同的能量向量。某一块中四个余数向量为 $y_a,y_b,y_c,y_d$，令 $u=y_c-y_b$。由等差关系，

$$
\|y_a\|^2+\|y_d\|^2
=\|y_b\|^2+\|y_c\|^2+4\|u\|^2.
$$

该块若有 $t_i$ 个中等步长，则 $\|u\|^2\ge t_i w^2$。外侧平方和严格小于 $2(F_i+1)w^2$，内侧至少为 $2E_iw^2$。由整数性，

$$
F_i\ge E_i+2t_i.
$$

若块被 $E$ 或 $F$ 选中，则内侧或外侧的两个粗略记录相同。内侧距离逐位为 $|u_j|$，外侧为 $3|u_j|$。两种情形都给出 $2n|u_j|\le w$，故 $2\|u\|^2\le w^2$。这次取内侧平方和的严格上界和外侧的下界，

$$
2F_iw^2<2(E_i+1)w^2+2w^2,\qquad F_i\le E_i+1.
$$

引理 1 现在推出

$$
2\sum_i t_i\le |F|-|E|<m+2D .
$$

取 $T=m+2D$，这与 3.3 中的中等步长数量冲突。至此已排除每一种至多两色的非常值四项等差数列。见 [CoarseEnergy.label](../../formal/PathWeaverFormal/CoarseEnergy.lean) 与 [Multiscale.h_le](../../formal/PathWeaverFormal/Multiscale.lean)。

## 5. 显式参数

对整数 $k\ge1$，记 $\lambda=1+\lfloor\log_2 k\rfloor$，取

$$
p=2^k+1,\quad s=k,\quad m=D=k^{12},\quad n=k^2,\quad W=k^{14},
\qquad R=3k^{13},\qquad H=k^{13}.
$$

于是 $p^W\ge 2^{k^{15}}$，$W<k(H+1)$，$s(m+2D)=R$。引理 1 中取

$$
J=256k^4,\quad h=16\lambda,\quad l=32768k^{10}\lambda,\quad
t=k^6,\quad d=16k^{12}\lambda,\quad G=2^{16k^6\lambda}.
$$

逐项核对如下。

* $J+1\le 2^{13\lambda}$，所以 $U=mJ<2^h D$ 且 $2M\le2^d=G^t$。
* $K=(k^{12}+1)^{k^6+1}\le2^{26 k^6\lambda}$，$d\le 2^{18\lambda}$，故 $4dGK\le2^{62 k^6\lambda}$。
* 对 $b+D\le U=JD$，有 $2b^J\le(b+D)^J$，由二项展开的前两项即得。两边取 $128k^6\lambda$ 次方即得引理所需的余量。

所以查询长度 $L=4hl=2^{21}k^{10}\lambda^2$。按第 3、4 节的次序计数，八标签版本总颜色数至多

$$
8^W(1+W(p-1)^2)((Wp)^R+1)
\left[k((3W)^{R+H}+1)
\left((J+1)^m(32kn)^{nL}\right)^k\right]^s.
$$

所有因子取二进对数。三项全局开销分别至多 $3W$、$17k\lambda$、$49k^{14}\lambda$。每个尺度的偏移与商记录开销至多 $66k^{13}\lambda$，单个偏移的能量和粗略块至多 $13k^{12}\lambda+8\lambda nL$。总和至多 $2^{25}k^{14}\lambda^3$，这也涵盖上文的 $144$ 标签版本。所有编码值均为明确有限集合的元素，表和颜色的存在无需高效算法。

对 $N\ge2$，取 $j^{15}\le\ell(N)<(j+1)^{15}$。用 $k=j+1$ 的着色，$k\le2j$ 且 $\lambda\le\ell(\ell(N))+2$，得到第 1 节的整数定理。Lean 中颜色计数见 [PaletteCost](../../formal/PathWeaverFormal/PaletteCost.lean)，参数与换元见 [MultiscaleGrowth.at_scale 和 logarithmic](../../formal/PathWeaverFormal/MultiscaleGrowth.lean)。实数大 $O$ 与极限是纸笔推论。

## 6. 全局冲突图与分数覆盖

取 $[N]$ 的所有无序异点对为顶点，两个不同顶点若都出现在同一条四项等差数列的六个点对中，就令它们冲突。共享端点的点对也要计入。记这个图为 $P_N$。任何着色的全部同色点对组成集合 $S$。四个点至少三色，当且仅当六对中至多一对同色，所以合法性恰等于 $S$ 是 $P_N$ 的独立集。

对任意独立集 $S$，在 $[N]$ 上以 $S$ 为边集构造图 $G_S$。允许一个色类恰好选取 $G_S$ 的一个团。反过来，若所有色类都是团，则全部同色点对是 $S$ 的子集，仍为独立集。由此

$$
h(N)=\min_{S\ {\rm independent\ in}\ P_N}\chi(\overline{G_S}).
$$

见 [PairConflict.conflict_iff](../../formal/PathWeaverFormal/PairConflict.lean)。注意每个 $G_S$ 至多包含每条等差数列的一条边。这里没有暗中要求任意独立集都由一个着色精确产生。

对固定 $S$，给 $G_S$ 的团赋非负有理权重，使每个点被覆盖的权重至少为一，最小总权重记为 $\tau_S$，即补图的分数染色数。其对偶给顶点赋非负权重，限制每个团的总权重至多为一，最大化点权总和。弱对偶由加权双计数得到。记 $\tau(N)=\min_S\tau_S$。对 $N\ge1$ 有

$$
\tau(N)\le h(N)\le \lceil\tau(N)\rceil(1+\ell(N)).
$$

左侧由合法着色给出。右侧将团权清分母为多重列表。按权重抽 $\lceil\tau(N)\rceil$ 次，每个点漏掉的概率至多 $1/2$，独立重复 $1+\ell(N)$ 批，期望遗漏点数小于一。有一组样本覆盖所有点，把点分到第一个覆盖它的团即可。对偶方面，若**每个**可行 $S$ 都有一份满足团约束、总权重至少 $L$ 的点权，则 $h(N)\ge L$。见 [FractionalConflict](../../formal/PathWeaverFormal/FractionalConflict.lean)。Lean 验证的是整数化的覆盖、舍入和弱对偶证书，不依赖线性规划强对偶。

## 7. 下界来源和未解之处

令 $M=\lceil 2N/3\rceil$。取前 $M$ 个整数。若 $0\le a<b<c<M$ 且 $a+c=2b$，则 $3c<2N$，第四项 $c+(c-b)=(3c-a)/2<N$。因此任何三项正公差等差数列都能在 $[N]$ 内向右延长。独立集 $S$ 的每个团在这段上都是三项等差数列自由集，否则至少三个点对冲突。

若以 $r_3(M)$ 表示长度 $M$ 的区间内三项等差数列自由集的最大大小，则对 $N\ge1$，在这段上取均匀对偶权重 $1/r_3(M)$、其余点取零，就有

$$
h(N)\ \ge\ \tau(N)\ \ge\ \frac{M}{r_3(M)}.
$$

[FractionalConflict.lower](../../formal/PathWeaverFormal/FractionalConflict.lean) 在 Lean 中给出了整数式 $M\le h(N)r_3(M)$。

[能量极值与三项等差数列自由集](ROTH-ENVELOPE.zh-CN.md)、[保留交叉能量的迭代平滑](ROTH-RESTART.zh-CN.md)和[倍增谱矩](ROTH-POWER.zh-CN.md)给出相对密度上界。由 [Restart.lower_sharp](../../formal/PathWeaverFormal/Roth/Restart/Main.lean) 的整数不等式可得

$$
\log h(N)\ge (\log N)^{1/5}\exp(c\sqrt{\log\log N}).
$$

这一结论在本地 Lean 中无条件成立，手稿待独立审阅。结合上节的舍入界，$\log h(N)-\log\tau(N)=O(\log\log N)=o(\log h(N))$。分数松弛保留了对数主项，仍需独立估计 $\tau(N)$。[包含型选择器的两个下界](SELECTOR-LOWER.zh-CN.md)也已在 Lean 中验证，适用对象仅是特定的查询模型。尚无从任意合法着色反推同等规模选择器的论证。

目前得到的两端不匹配。它们不能确定 $\log h(N)$ 的增长阶，更不能推出 $h(N)$ 与某一已知函数相差常数倍。
