# 交替使用内外端点的四项等差数列着色

2026-12-20 · Erdős 第 160 号问题 · 上界手稿

## 1. 结果和证明结构

以 $h(N)$ 表示给 $[N]=\{0,\dots,N-1\}$ 着色的最少颜色数，要求每条正公差四项等差数列出现至少三种颜色。全文 $\log$ 取底 $2$，$\ell x=\lfloor\log x\rfloor$，$\ell^j$ 表示迭代。对充分大的 $N$，有

$$
\boxed{\log h(N)\le (\log N)^{7/10}2^{O((\log\log\log N)^2)}}.
$$

[Alternating.logarithmic](../../formal/PathWeaverFormal/Alternating/Main.lean) 在 $\ell^2 N\ge60$ 时证明

$$
(\ell h(N))^{10}\le(\ell N)^7\,2^{130000+700(\ell^3N+2)^2}.
$$

开十次方后用 $\log h(N)<\ell h(N)+1$ 即得实数结论。以上整数定理在 Lean 核心库上成立，不调用外部分析或概率定理。文末给出下界与研究范围。

### 原题

[Erdős 1989 年原文，第 143 页](https://combinatorica.hu/~p_erdos/1989-35.pdf#page=12)询问他和 Freud 提出的分组问题。把 $1,\ldots,N$ 分为 $r$ 个非空组，多大的 $r$ 仍能保证某两个不同组的并里出现四项等差数列？

平移后可用 $[N]$。当 $2\le r\le N$ 时，没有这两个组，等价于每条四项等差数列至少有三色。单色数列也落在某两个不同组的并内。最小合法着色必用完所有颜色，否则可去掉空颜色。再把非单点组逐一拆分，合法性保持。因此有保证当且仅当 $r<h(N)$。当 $N\ge4$ 时，$3\le h(N)\le N$，原题最大组数恰为 $h(N)-1$。小于 $4$ 时没有所求数列，不套用这个最大值公式。见 [PairConflict.original_threshold](../../formal/PathWeaverFormal/PairConflict.lean)。

### 出发点

[555tery 的公开研究记录第 32 条](https://github.com/555tery/quandle-orbit-series/issues/135)给出薄球壳的候选上界，见[整数格实现](THIN-SHELL.zh-CN.md)。这里保留它的符号投影与外端点分桶。第 2 至 5 节重述用到的基本引理，方便独立阅读。分块选择的早期做法可参见 [Arifuddin 和 Davis 的四项版本](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ruzsa-uniform-progressions/erdos-160/colouring.md)。

核心变化是分别预算外端点和内端点的标签。外端点分桶时，它们支付所有子块的费用，内端点只需记很短的子块列表。若下一层仍以同一方向分桶，第一笔费用将反复相乘。第 6 节构造反过来的分桶方式。这样可以在两侧交替安排昂贵的全块记录。第 7 至 8 节把任意多层组合，并给出一组平衡费用的具体参数。本文不作优先权声明。

## 2. 数位归约

取奇整数 $p\ge3$，设 $N\le p^D$，把 $[N]$ 中各数写成 $D$ 位向量，左侧补零。全程使用欧氏范数，球的参数、步长范围和尺度都以**平方**计。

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

余下工作是排除 ABBA。将四个数位向量依次写成 $a,b,c,d$。对它们施加同一个整数线性变换 $A$ 后，四个像仍逐坐标等差。我们要保证在某个尺度上，有正比例的块同时看到大小合适的步长。为此先构造 $A$。

## 3. 对所有方向同时有效的符号矩阵

**引理 1。** 给定正整数 $D,W$，$M=16384D$。存在一个 $M\times D$ 的 $\{\pm1\}$ 矩阵 $A$，对每个整数向量 $x$，若 $0<V=\|x\|^2\le W$，则

$$
\|Ax\|^2\le1024MV,\qquad
\#\{i:128(Ax)_i^2\ge V\}\ge M/512.
$$

所有概率均指有限集合上的均匀抽样，独立抽样允许重复。Lean 以列表的长度和满足条件的条目数表示概率，清分母后仅需整数运算。

### 3.1 一个固定向量的矩

先固定 $x\ne0$。取独立均匀符号 $\varepsilon_i$，记 $U=\sum_i\varepsilon_i x_i$，$X=U^2$。有 $\mathbb EX=V$，且对 $r\ge0$，

$$
\mathbb E X^{r+1}\le 2(2r+1)V\mathbb E X^r.
$$

事实上，展开一个因子 $U$，将 $\mathbb E[\varepsilon_i x_i U^{2r+1}]$ 与翻转第 $i$ 个符号后的表达式平均。若翻转后为 $U'$，则 $|U-U'|=2|x_i|$。用

$$
|u^l-v^l|\le l|u-v|(|u|^{l-1}+|v|^{l-1})\qquad(l\ge1)
$$

估计幂差，再对 $i$ 求和即可。特别地 $\mathbb EX^2\le6V^2$。由逐点不等式

$$
64VX\le X^2+32V^2+1024V^2{\bf1}_{2X\ge V}
$$

得 $\Pr(2X\ge V)\ge1/64$。该不等式在 $2X<V$ 时直接成立，在另一情形使用 $(X-32V)^2\ge0$。

### 3.2 两个尾部估计

独立取 $M$ 行，得到 $X_1,\ldots,X_M$。称 $2X_i\ge V$ 为成功。将成功的行赋值 $1$，其余赋值 $2$。记一行的赋值为 $f$，则 $\mathbb Ef\le2-1/64$。由 $(1-1/u)^u\le1/2$（正整数 $u$，用二项式展开即得），有 $(\mathbb Ef)^{128}\le2^{127}$。当成功行数至多 $t=M/256=64D$ 时，赋值的乘积至少 $2^{M-t}$。独立性和期望上界给出

$$
\Pr(\#\text{成功行}\le t)\le 2^{-t}.
$$

再取 $B'=16MV$，设 $U_{j,r}=\mathbb E[(B'+X)^j X^r]$。由 3.1 的矩估计，

$$
B'U_{j,r+1}\le4V((r+1)B'U_{j,r}+jU_{j,r+1}).
$$

可按 $j$ 归纳。$j=0$ 时是矩估计。由 $U_{j+1,r}=B'U_{j,r}+U_{j,r+1}$，将 $r$ 处归纳式乘 $B'$ 后与 $r+1$ 处相加。所需余量是 $4VU_{j,r+2}\ge0$。置 $r=0$，当 $j\le M$ 时得 $U_{j,1}\le8VU_{j,0}$。故

$$
U_{M,0}\le(B'+8V)^M\le2(B')^M.
$$

末式可由 $(1+1/(2M))^M\le\sum_{i=0}^M 2^{-i}\le2$ 得到。当 $\sum_i X_i\ge64MV=4B'$ 时，展开乘积可知 $\prod_i(B'+X_i)\ge4(B')^M$。比较该乘积的 $M$ 次幂和期望，利用各行独立，得

$$
\Pr\left(\sum_i X_i\ge64MV\right)\le 2^{-M}.
$$

见 [SignMoments](../../formal/PathWeaverFormal/SignMoments.lean) 和 [ProjectionTails](../../formal/PathWeaverFormal/ProjectionTails.lean)。

### 3.3 从整数网推广到整个球

令 $V_e(b)$ 表示 $\mathbb Z^e$ 中范数平方至多 $b$ 的点数。对整数 $z\ge2,w\ge1$，有

$$
V_e(zw)\le3^e V_e(\lfloor z/2\rfloor w).
$$

把每个坐标除以二向零取整。范数平方至多为原来的四分之一，每个输出坐标至多有三个原像。

取 $R=2^{28}W$。在范数平方至多 $R$ 的整数球内选一个极大子集 $\mathcal Y$，使不同点的距离平方大于 $4W$。由极大性，球内每个点 $x$ 都有 $y\in\mathcal Y$ 满足 $\|x-y\|^2\le4W$。以 $\mathcal Y$ 中的点为中心，平移范数平方至多 $W$ 的整数球，得到的不交集合均在范数平方至多 $2^{30}W$ 的球内。故

$$
|\mathcal Y|\le V_D(2^{30}W)/V_D(W)\le3^{30D}\le2^{60D}.
$$

在所有非零网点上合并 3.2 的两种失败事件，总概率至多 $2^{60D}(2^{-64D}+2^{-M})<1$。可固定矩阵使每个非零网点 $y$ 都有 $\|Ay\|^2\le64M\|y\|^2$，且超过 $M/256$ 个坐标满足 $2(Ay)_i^2\ge\|y\|^2$。前一式在零点也成立。

令 $P$ 为整个整数球上 $\|Ax\|^2$ 的最大值。在最大点 $x$ 取上述近邻 $y$。$8192(x-y)$ 仍在球内，故

$$
P\le 2\|Ay\|^2+2\|A(x-y)\|^2\le128MR+2P/8192^2,\qquad P\le256MR.
$$

若 $R/4\le\|x\|^2\le R$，则 $\|Ax\|^2\le1024M\|x\|^2$。近邻 $y$ 满足 $\|y\|^2\ge R/16$，因为 $\|x\|^2\le2\|y\|^2+8W$。超过 $M/256$ 个坐标有 $(Ay)_i^2\ge R/32$。由 $\|A(x-y)\|^2\le256MR/8192^2$，至多 $M/512$ 个坐标有 $(A(x-y))_i^2\ge R/128$。除去这些坐标，余下的成功坐标都满足 $(Ax)_i^2\ge R/128$。

任意 $0<\|x\|^2\le W$ 的整数向量都能乘一个正整数进入这个环带，取第一个使范数平方达到 $R/4$ 的正整数倍即可。两个结论对正整数倍齐次，这就证明了引理 1。见 [LatticeNet](../../formal/PathWeaverFormal/LatticeNet.lean) 和 [UniformProjection.uniform](../../formal/PathWeaverFormal/UniformProjection.lean)。

### 3.4 分块与尺度

一层的输入为有限列表 $X$，每项附有一个 $[-B,B]^D$ 中的整数向量，允许重复。令 $M=mn=16384D$，要求 $n\ge131072$，并取 $s$ 使 $nD(2B)^2<2^s$。在引理 1 中取 $W=D(2B)^2$，将同一个矩阵用于全体输入。每个输出坐标在 $[-DB,DB]$ 中，按顺序分成 $m$ 个长 $n$ 的块。设

$$
g=2048,\quad C=2^{41},\quad w_e=2^{2e},\quad 0\le e<s .
$$

对任意两个向量之差 $x\ne0$，令 $V=\|x\|^2$，$T=nV$，$E_i$ 为 $Ax$ 的第 $i$ 块的平方范数。存在一个 $e$，使至少 $m/g$ 个块满足

$$
w_e\le E_i\le Cw_e. \tag{1}
$$

若 $E_i<T/131072$，该块有 $(Ax)_j^2\ge V/128$ 的行少于 $n/1024$。全部这类行至少有 $mn/512$ 个，所以至少 $m/1024$ 个块有 $E_i\ge T/131072$。又因 $\sum_i E_i\le1024mT$，至多 $m/4096$ 个块有 $E_i\ge4194304T$。由于 $131072\le T<2^s$，可取 $131072\cdot2^z\le T<262144\cdot 2^z$ 的二进尺度。取 $e=\lfloor z/2\rfloor$ 即可。见 [Alternating.project_all](../../formal/PathWeaverFormal/Alternating/Project.lean)。

## 4. 两种分桶共用的有限抽样引理

固定尺度 $w=w_e$。在每个块上准备大小为 $Z$ 的候选中心列表。对每个块向量 $v$，定义三个中心集，分别称为近区、深区和扩张区。这里的“近”只表示可供选择。假设近区包含在扩张区中，共同的整数 $q=2^{6g+1}$ 和正整数 $H,Y$ 满足

$$
\#\text{近区}=Y,\qquad \#\text{深区}\le Y/q,\qquad \#\text{扩张区}\le HY.
$$

在候选中心列表中补入空记号，使长度为 $4HYZ$。空记号不满足任何距离条件。一张表有 $8H$ 个桶，每个桶独立抽取 $Z$ 次，每次均从补齐的列表中等概率有放回地抽取。对输入块 $v$，若一个桶中某一次抽到近中心，其他各次都没有抽到扩张区的中心，就称此桶对 $v$ 隔离。满足这一条件的特殊位置唯一。单桶隔离概率至少为

$$
Z\cdot\frac{1}{4HZ}\left(1-\frac1{4Z}\right)^{Z-1}\ge\frac1{8H}.
$$

因此至少有一个隔离桶的概率不小于 $1/2$。表中任一位置抽到深区中心的概率合计至多 $8HZ\cdot(4qHZ)^{-1}=2/q$。称整表存在隔离桶且全表无深区命中时为可用，则一表可用的概率至少为 $1/4$。见 [IsolatedSamples.prob](../../formal/PathWeaverFormal/IsolatedSamples.lean)。

把 $m$ 个块的独立随机表合为一套。对一个数 $x$，若每块都可用，称该套可用。若至少 $m/g$ 个块出现深区命中，称该套危险。对固定 $x$，一套可用的概率至少 $4^{-m}$。一套危险的概率至多

$$
2^m(2/q)^{\lceil m/g\rceil}\le2^{-5m},
$$

因为可以枚举命中块的子集，再利用独立性。

令 $d_0$ 为正整数，$L=4^m d_0$，每个尺度独立抽 $L$ 套。一个数找不到可用套的概率至多 $2^{-d_0}$，分成 $d_0$ 批、每批 $4^m$ 套即可。它有至少 $d_0$ 套危险的概率至多

$$
(L 2^{-5m})^{d_0}\le2^{-d_0},
$$

这里用到 $2d_0\le2^{3m}$。若 $4|X|\le 2^{d_0}$，故在此尺度可以同时对全部输入固定抽样结果，使每个数都有可用套，危险套数小于 $d_0$。逐尺度固定即可。

对每个输入项，记录在此尺度选的一套可用表的编号和每个块的隔离桶号，费用为 $L(8H)^m$ 种取值。反向分桶会在这个记录上增加边界信息。对任意一套表，出现深区命中的块下标集合记为 $P$，若 $|P|\ge m/g$，称为大测试集。一项输入在全部尺度合计产生少于 $sd_0$ 个大测试集。若 $2sd_0\le2^u$，该项可以选择一个长 $gu$ 的下标序列，命中它的每个大测试集。事实上，每批均匀有放回抽 $g$ 次，漏掉一个大测试集的概率至多 $1/2$。独立取 $u$ 批后，所有漏选概率之和小于一。见 [Shell.product](../../formal/PathWeaverFormal/ShellPalette.lean) 与 [ShellTables.hitting](../../formal/PathWeaverFormal/ShellTables.lean)。

## 5. 正向分桶

假设 $n=h_0^2$。在固定的尺度 $w$，取

$$
J=(1+18C)h_0,\qquad H=q^J.
$$

在 $0\le r\le n+J$ 的整数中取一个使 $V_n(rw)/q^r$ 最大的 $r$，记 $Y=V_n(rw)>0$。必有 $r\le n$。否则由 3.3 的体积比和 $q\ge16$，

$$
V_n(rw)\le3^nV_n(\lfloor r/2\rfloor w)
<q^{r-\lfloor r/2\rfloor}V_n(\lfloor r/2\rfloor w),
$$

与最大性矛盾。把所有候选中心取在整数盒 $[-DB-(r+J)w,DB+(r+J)w]^n$ 内，记其大小为 $Z$。对每个输入块 $v\in[-DB,DB]^n$，中心 $y$ 按如下三个条件计数。

| 条件 | 距离限制 | 中心个数 |
|---|---|---|
| 近 | $\|v-y\|^2\le rw$ | $Y$ |
| 深 | $\|v-y\|^2+w\le rw$ | 至多 $Y/q$ |
| 扩张 | $\|v-y\|^2\le(r+J)w$ | 至多 $HY$ |

这些平移后的球全部落在候选盒内。后两项直接比较最大点与 $r-1,r+J$，若 $r=0$ 则深区为空。见 [LatticeBalls.good_radius](../../formal/PathWeaverFormal/LatticeBalls.lean)。

暂用 $a,b,c,d$ 表示同一块的四个投影向量，它们逐坐标等差。假设满足 (1)，即 $w\le\|b-c\|^2\le Cw$，且 $a,d$ 在同一张表的同一隔离桶中各自选到近中心。对 $d$ 的近中心 $y$，

$$
\begin{aligned}
h_0\|a-y\|^2
&\le(h_0+1)\|d-y\|^2+9h_0(h_0+1)\|b-c\|^2\\
&\le ((h_0+1)r+9h_0(h_0+1)C)w\\
&\le h_0(r+J)w .
\end{aligned}
$$

首行由 $a-d=3(b-c)$ 及平方非负得到，末行使用 $r\le n=h_0^2$。故该中心也在 $a$ 的扩张区，因隔离性，两端选中的抽取位置相同，中心相同。此时等差关系给出

$$
3\|b-y\|^2+6\|b-c\|^2=2\|a-y\|^2+\|d-y\|^2\le3rw.
$$

于是 $y$ 落入 $b$ 的深区。见 [ShellGeometry](../../formal/PathWeaverFormal/ShellGeometry.lean)。

外端点 $a,d$ 所选的套号和全部桶号相同时，取 (1) 给出的尺度，至少 $m/g$ 个块对 $b$ 命中深区。故 $b$ 有一个大测试集 $P$，而且在其**每一个**块上 $b_i\ne c_i$。否则某块上 $a_i=b_i$，但 $a$ 所选的可用套从未对 $a$ 命中深区。这里 $P$ 中的块不必全部满足 (1)。见 [Shell.one_scale](../../formal/PathWeaverFormal/ShellPalette.lean)。

## 6. 反向分桶

现在要求 $b,c$ 的记录相同能在 $a$ 处产生大测试集。设 $n\le 2^{3A}$，令 $L_0=2^e$，$w=L_0^2$，$Q=2q$。本节对平移向量 $x=v-y$ 施加限制，$v$ 是输入块，$y$ 是中心。中心列表为整数盒 $[-DB-L_0,DB+L_0]^n$。

### 6.1 盒内的远端

写 $\mathcal B=[-L_0,L_0]^n\cap\mathbb Z^n$。定义

$$
\mathcal V_j=\{x\in\mathcal B:nw-\|x\|^2\le jw\},\qquad V_j=|\mathcal V_j|.
$$

取非负整数 $r$ 使 $V_r/Q^r$ 最大。因 $j\ge n$ 时集合不再变化，可取 $0\le r\le n$，$V_r>0$。立刻有 $V_{r+j}\le Q^j V_r$，以及 $QV_{r-1}\le V_r$，其中 $V_{-1}=0$。**深区**定义为 $x\in\mathcal V_{r-1}$。

同一坐标的值不会过分集中。对任意位置 $i$ 和整数 $z$，有

$$
(2L_0+1)|\{x\in\mathcal V_r:x_i=z\}|\le V_{r+1}\le QV_r .
$$

把 $x_i=z$ 改成盒中任意一个整数，平方范数至多减少 $w$，原向量和替换值都可恢复。见 [Fibre](../../formal/PathWeaverFormal/Alternating/Fibre.lean)。

### 6.2 边界标签

对 $|z|\le L_0$ 定义

$$
T(z)=(\ell(L_0+1+z),\ell(L_0+1-z)).
$$

若 $T(z)=T(z')$，则 $|2z-z'|\le L_0$。事实上同属一个二进区间的两个正整数 $v,v'$ 满足 $2v-v'\ge1$，分别用于两侧即可。每个标签至多 $(s+4)^2$ 种取值。

令 $b_0=2^{\max(e-A,0)}$。当 $A\le e$ 时，对两种符号，把 $L_0+1\pm z$ 与某个 $2^j$ 距离不超过 $b_0$ 的值 $z$ 标记，$e-A\le j\le e+2$。当 $A>e$ 时不标记任何值。记所有标记为 $\mathcal M$。有

$$
2^A|\mathcal M|\le 4(A+3)(2L_0+1).
$$

这是因为在第一种情形，标记数至多 $2(A+3)(2b_0+1)$。如果 $z$ 未标记、$|z|\le L_0$ 且 $|z-z'|<b_0$，那么 $|z'|\le L_0$ 且 $T(z)=T(z')$。当 $A\le e$，两侧距离都超过 $b_0$，否则已被 $j=e-A$ 标记。若改变二进区间就会跨过上述某个分界，亦与未标记矛盾。当 $A>e$，条件直接给出 $z=z'$。见 [Faces](../../formal/PathWeaverFormal/Alternating/Faces.lean)。

对 $\mathcal V_r$ 上均匀的 $x$，由单坐标估计，标记坐标数的期望至多 $4Q(A+3)2^{2A}$。称标记数至多 $R_0=16Q(A+3)2^{2A}$ 时为合格。定义**近区**为 $\mathcal V_r$ 中的合格向量，大小记为 $Y$。至少四分之三合格，以下只用 $2Y\ge V_r$。因此深区大小至多 $V_r/Q\le Y/q$。见 [Trim](../../formal/PathWeaverFormal/Alternating/Trim.lean)。

若 $x$ 在近区且 $\|x-x'\|^2\le Cw$，把标记坐标和 $|x_i-x'_i|\ge b_0$ 的坐标合称例外。因 $L_0\le b_0 2^A$，总数至多

$$
R=R_0+C2^{2A}.
$$

若 $x'$ 也在盒内，两向量的标签串只可能在例外坐标不同。在长度 $n$、字母表大小 $P$ 的词上，把不同且至多相差 $R$ 处的词连边。每个邻居可以由 $R$ 个位置和对应的替换值描述，允许用原值补齐。贪心着色只需 $(nP)^R+1$ 色。因此只需记

$$
E=(n(s+4)^2)^R+1
$$

种可能编码。同码时所有坐标的标签相同，从而 $2x-x'\in\mathcal B$。见 [EdgeCode](../../formal/PathWeaverFormal/Alternating/EdgeCode.lean)。

### 6.3 扩张区的体积

定义**扩张区**为与至少一个近区向量 $x$ 的距离平方不超过 $Cw$ 的所有 $x'$。对 $x'$ 逐坐标写成

$$
x'_i=v_i+(2L_0+1)c_i,\qquad |v_i|\le L_0 .
$$

非例外坐标有 $v_i=x'_i$ 和 $c_i=0$。每坐标 $|x'_i|\le(1+\sqrt C)L_0$，故 $|c_i|\le C+2$。记录 $R$ 个位置及其商即可确定整个商向量，用零商或重复位置补齐。这一步的颜色预算不含 $L_0$ 的幂。

一个例外坐标造成的平方范数损失至多 $w$。其他坐标损失至多 $2L_0(b_0-1)$，而 $2nL_0(b_0-1)\le 2\cdot 2^{2A}w$。当 $A>e$ 左端为零，否则用 $n\le 2^{3A}$ 和 $b_0=L_0/2^A$ 即得。故 $v\in\mathcal V_{r+J'}$，其中 $J'=R+2\cdot 2^{2A}$。从 $v$ 和商向量可恢复 $x'$。总数至多 $HY$，其中

$$
H=2Q^{J'}\big[n(2(C+2)+1)\big]^R.
$$

若对应中心超出候选盒，直接忽略即可。近区和深区平移后全部在候选盒内。至此三个计数都满足第 4 节要求。见 [Fold](../../formal/PathWeaverFormal/Alternating/Fold.lean) 和 [Expansion](../../formal/PathWeaverFormal/Alternating/Expansion.lean)。

### 6.4 内端点相同记录的推论

每个输入在每个尺度的记录包括所选套号、逐块隔离桶号，以及各桶唯一近中心给出的边界编码。每尺度的取值数至多 $L(8HE)^m$。

若 $b,c$ 的记录相同，在 (1) 的任一块上，$c$ 的近中心也落在 $b$ 的扩张区。因此同桶隔离迫使抽取位置相同，记共同中心为 $y$。取 $x=b-y,x'=c-y$。由同码性 $a-y=2x-x'$ 在盒内。又因 $x$ 在近区，$x'$ 不在深区，

$$
\|x\|^2\ge (n-r)w,\qquad
\|x'\|^2<(n-r+1)w.
$$

由等差关系，

$$
\|a-y\|^2=2\|x\|^2+2\|b-c\|^2-\|x'\|^2>(n-r+1)w .
$$

所以 $a$ 命中深区，进而产生一个大测试集 $P$。对其每个元素仍有 $b_i\ne c_i$，因为 $b$ 在所选套中从未命中深区。见 [Alternating.reverse_scale](../../formal/PathWeaverFormal/Alternating/Reverse.lean)。

## 7. 递归合并

称一对标签 $F,G$ 能分离某个输入族，若对族中任意逐坐标等差的四项 $a,b,c,d$，当 $b\ne c$ 时不可能同时有 $F(a)=F(d)$ 和 $G(b)=G(c)$。记两侧标签的取值数上界为 $(U,V)$。在每个投影块上独立选择这样的子标签 $F_i,G_i$，输入列表仍是原列表，只改变各项附带的向量。设 $P_+$ 和 $P_-$ 分别为正反两种分桶一尺度的取值数。

* 正向时，新 $F$ 保存所有尺度的分桶记录及全部 $F_i$，新 $G$ 保存第 4 节的短序列及选中位置的 $G_i$。费用为
  $$
  (P_+^s U^m,\ (mV)^{gu}).
  $$
* 反向时，新 $G$ 保存所有尺度的分桶记录及全部 $G_i$，新 $F$ 保存短序列及相应的 $F_i$。费用为
  $$
  ((mU)^{gu},\ P_-^s V^m).
  $$

以正向为例。若外端点的记录相同，第 5 节在 $b$ 处产生大测试集 $P$。内端点标签相同时，两个序列完全相同，且各选中位置的 $G_i$ 相同。取命中 $P$ 的位置 $i$，则 $b_i\ne c_i$，外侧和内侧的对应子标签又都相同，与子标签的分离性质冲突。反向情形由第 6 节在 $a$ 处产生大测试集，再用 $a,d$ 的短序列和 $b,c$ 的全部子标签即可。某一层的子标签对全部尺度共用。见 [Merge](../../formal/PathWeaverFormal/Alternating/Merge.lean) 和 [Palette](../../formal/PathWeaverFormal/Alternating/Palette.lean)。

叶子上直接取常量 $F$ 和记录全部向量的 $G$。在根上把 $F,G$ 及第 2 节的数位标签与平方和合为一种颜色。若存在至多两色的四项等差数列，第 2 节给出逐坐标等差的 ABBA，分离性质排除了这种可能。

## 8. 费用和换元

取 $k\ge2$，$\lambda=\ell k+1$，

$$
p=2^{2^{18k}}+1,\quad D=2^{42k},\quad
N\le2^{2^{60k}}\le p^D,\quad
s=2^{18k+8},\quad d_0=2^{60k+2},\quad u=128k.
$$

用 $b$ 表示当前维数的二进对数。每步将 $b$ 降至 $c=b-6t$，取 $m=2^{14+6t}, n=2^c$。所有切分均满足 $\lambda\le t\le 2k$，$17\le c<b\le42k$。当前输入坐标绝对值的上界取

$$
B_b=2^{2^{18k}+1+(42k-b)42k}.
$$

根上 $p\le B_{42k}$，每步有 $2^b B_b\le B_c$。因 $42k\le2^{9k}$，有 $\log B_b\le 2^{18k+2}$，从而 $2^{b+c}(2B_b)^2<2^s$。又 $4N\le2^{d_0}$，$2d_0\le2^{3m}$，$2sd_0\le2^u$。所以前文所有抽样和投影都能进行。

把标签上界写作 $2^{2^x}$，以 $x$ 计费。两组标签合并最多把较大费用增加 $1$。当子标签的费用为 $x$，保存全部子标签的费用至多 $x+14+6t$，只保存短序列及相应子标签的费用至多 $x+30+2\lambda$。因为 $gu=2^{18}k$，$\log m=14+6t\le 2^{7+\lambda}$，后者可由 $(m2^{2^x})^{gu}$ 直接得到。分桶部分有以下余量充足的上界。

| 方向 | 块大小 | 全部尺度分桶费用 |
|---|---|---|
| 正向 | $n=2^{2A}$ | $18k+6t+A+120+\lambda$ |
| 反向 | $n=2^{3A}$ | $18k+6t+2A+12420+2\lambda$ |

例如 $P_+=4^m d_0(8q^{(1+18C)2^A})^m$。反向有 $R\le2^{2A+12304+\lambda}$，$\log Q=12290$。由第 6 节公式得 $E,H$ 的费用分别至多 $2A+12328+2\lambda$ 和 $2A+12380+2\lambda$。代入 $P_-=4^m d_0(8HE)^m$ 再取 $s$ 次幂即得。具体整数估计见 [Costs](../../formal/PathWeaverFormal/Alternating/Costs.lean)、[Caps](../../formal/PathWeaverFormal/Alternating/Caps.lean)、[Stage](../../formal/PathWeaverFormal/Alternating/Stage.lean)。

### 8.1 切分顺序

根上先正向切 $t=k$。其后用状态 $i$ 表示已完成的反向切分参数之和，初值 $0$。每轮反向切 $t$，再正向切同一 $t$，最后把 $i$ 增到 $i+t$。当 $2k-i\le i+3\lambda$ 时取剩余量 $t=2k-i$ 并结束，否则取 $t=i+2\lambda$。非末轮留下的量大于 $\lambda$，且 $i+2\lambda$ 翻倍。因此至多 $\lambda+1$ 轮。

更精确地，令

$$
T_j=12500+10\lambda+(50+4\lambda)j .
$$

若 $i=2k$ 或 $i+\lambda\le2k$，且 $2k+2\lambda\le(i+2\lambda)2^j$，在维数 $2^{36k-12i}$ 上两侧费用可控制在

$$
(36k-6i+T_j,\ 42k-6i+T_j).
$$

对 $j$ 归纳。$i=2k$ 时维数 $2^{12k}$，叶子内侧费用至多 $30k+4$，外侧为常量。这也处理了 $j=0$。设还可用 $j+1$ 轮。按上述规则选 $t$，在 $i+t$ 处使用 $j$ 轮归纳界。先向上合并正向步，此时 $A=18k-6(i+t)$，得到费用

$$
(36k-6i+T_j+16,\ 42k-6(i+t)+T_j+30+2\lambda).
$$

再向上合并反向步，此时 $A=12k-4i-2t$，分桶费用中 $18k+6t+2A=42k-6i+2(t-i)\le42k-6i+6\lambda$。代入第 7 节的反向公式，两侧分别不超过所求 $j+1$ 轮上界。见 [Schedule](../../formal/PathWeaverFormal/Alternating/Schedule.lean)。

### 8.2 根与整数形式

取 $i=0,j=\lambda+1$，再向上合并根的正向步。令 $E_k=T_{\lambda+1}+30+2\lambda=12580+66\lambda+4\lambda^2$。两侧费用均至多 $42k+E_k$。数位防进位标签和平方和费用至多 $42k+4$，因为其取值数为至多 $8^D(1+D(p-1)^2)$，即使改用第 2 节直接证明的 $144$ 标签，费用也在这个范围内。故

$$
h(N)\le 2^{2^{42k+E_k+2}} .
$$

令 $q_0=\ell^2 N\ge60$，取 $k=\lfloor q_0/60\rfloor+1$。此时 $N\le 2^{2^{60k}}$，$\lambda\le\ell q_0+2$，$420k\le7q_0+420$。又 $420+10(E_k+2)\le130000+700(\ell q_0+2)^2$，以及 $2^{q_0}\le\ell N$，这就给出第 1 节的整数结论。

## 9. 离原题的距离

这里 $\tau(N)$ 为所有不含冲突的点对图上分数团覆盖数的最小值。冲突指同一四项等差数列内的两个不同点对。令 $M=\lceil 2N/3\rceil$。取前 $M$ 个整数。若 $0\le a<b<c<M$ 且 $a+c=2b$，则 $3c<2N$，第四项 $c+(c-b)=(3c-a)/2<N$。因此任何三项正公差等差数列都能在 $[N]$ 内向右延长。在同色点对构成的图中，每个团在这段上都是三项等差数列自由集，否则至少三个点对冲突。

若以 $r_3(M)$ 表示长度 $M$ 的区间内三项等差数列自由集的最大大小，则对 $N\ge1$，在这段上取均匀对偶权重 $1/r_3(M)$、其余点取零，就有

$$
h(N)\ \ge\ \tau(N)\ \ge\ \frac{M}{r_3(M)}.
$$

[FractionalConflict.lower](../../formal/PathWeaverFormal/FractionalConflict.lean) 在 Lean 中给出了整数式 $M\le h(N)r_3(M)$。

[能量极值与三项等差数列自由集](ROTH-ENVELOPE.zh-CN.md)、[保留交叉能量的迭代平滑](ROTH-RESTART.zh-CN.md)和[倍增谱矩](ROTH-POWER.zh-CN.md)给出相对密度上界。由 [Restart.lower_sharp](../../formal/PathWeaverFormal/Roth/Restart/Main.lean) 的整数不等式可得

$$
\log h(N)\ge (\log N)^{1/5}\exp(c\sqrt{\log\log N}).
$$

这一结论在本地 Lean 中无条件成立，手稿待独立审阅。结合[全局冲突图和分数覆盖](THIN-SHELL.zh-CN.md#7-全局冲突图与分数覆盖)中定义的 $\tau(N)$ 和舍入界，$\log h(N)-\log\tau(N)=O(\log\log N)=o(\log h(N))$。分数松弛保留了对数主项，仍需独立估计 $\tau(N)$。[包含型选择器的两个下界](SELECTOR-LOWER.zh-CN.md)也已在 Lean 中验证，适用对象仅是特定的查询模型。尚无从任意合法着色反推同等规模选择器的论证。

目前得到的两端不匹配。它们不能确定 $\log h(N)$ 的增长阶，更不能推出 $h(N)$ 与某一已知函数相差常数倍。
