# 逐层换进制的四项等差数列着色

2026-12-20 · Erdős 第 160 号问题 · 研究手稿

## 1. 结论

本文用 $\log$ 表示以 $2$ 为底的对数，$\ell x=\lfloor\log x\rfloor$，$\ell^j x$ 表示迭代。令 $[N]=\{0,\ldots,N-1\}$，$h(N)$ 为给 $[N]$ 着色所需的最少颜色数，要求每条正公差四项等差数列至少有三色。本文证明

$$
\boxed{\log h(N)\le(\log N)^{2/3}
  \exp\!\left(O\!\left(\sqrt{\log\log N\cdot\log\log\log N}\right)\right)}.
$$

具体地，[Cascade.logarithmic](../../formal/PathWeaverFormal/Alternating/CascadeMain.lean) 证明当 $\ell^2N\ge54$ 时，存在自然数 $R$ 满足

$$
 R^2\le 10^6\,\ell^2N\,(\ell^3N+1),
 \qquad (\ell h(N))^3\le(\ell N)^2 2^R. \tag{1}
$$

取立方根，再用 $\log h(N)<\ell h(N)+1$ 即得上述实数上界。式 (1) 由 Lean 验证。实数换元是纸笔推论。

### 原题

[Erdős 1989 年原文第 143 页](https://combinatorica.hu/~p_erdos/1989-35.pdf#page=12)问，最多分成多少个非空组仍能保证某两个不同组的并集包含四项等差数列。对 $N\ge4$ 答案是 $h(N)-1$。因为组数至少为二时，某条数列至多两色恰好表示存在这样的两组，包括数列只用一色的情形。最小合法着色没有空颜色，拆分色类仍合法，所以超过该阈值后直到 $N$ 组都存在反例。平移一个单位不影响等差关系。参见 [PairConflict.original_threshold](../../formal/PathWeaverFormal/PairConflict.lean)。

### 证明思路和来源

先用数位标签和平方和，把问题化为排除逐坐标等差的 ABBA。对四个向量 $a,b,c,d$，我们分别构造标签 $F,G$，要求 $b\ne c$ 时不能同时有 $F(a)=F(d)$ 和 $G(b)=G(c)$。称这样的两个标签能分离输入。最终把两侧标签合为一种颜色。

本文采用[整数格薄球壳证明](THIN-SHELL.zh-CN.md)的正向分桶。薄球壳的出发点可见 [555tery 的公开研究记录第 32 条](https://github.com/555tery/quandle-orbit-series/issues/135)。分块选择的早期路线参见 [Arifuddin 和 Davis 的四项版本](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ruzsa-uniform-progressions/erdos-160/colouring.md)。本文不作优先权声明。

正向分桶使 $F$ 需要记录所有子块，$G$ 只记录少数几个。直接重复会使外侧负担过大。[前一稿](ALTERNATING.zh-CN.md)在奇偶层交替使用内外两种分桶。这里利用一个不同的事实，每次投影后都可以换进制，减少每个坐标的位长，把维数恢复到原来的值，且所有新进位标签都由 $G$ 支付。位长变短使外侧每层的尺度数随之减少。下面先重述所需要的基础引理，随后详细说明换进制和递归计费。全文只需要正向分桶。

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
w_e\le E_i\le Cw_e. \tag{2}
$$

若 $E_i<T/131072$，该块有 $(Ax)_j^2\ge V/128$ 的行少于 $n/1024$。全部这类行至少有 $mn/512$ 个，所以至少 $m/1024$ 个块有 $E_i\ge T/131072$。又因 $\sum_i E_i\le1024mT$，至多 $m/4096$ 个块有 $E_i\ge4194304T$。由于 $131072\le T<2^s$，可取 $131072\cdot2^z\le T<262144\cdot 2^z$ 的二进尺度。取 $e=\lfloor z/2\rfloor$ 即可。见 [Alternating.project_all](../../formal/PathWeaverFormal/Alternating/Project.lean)。

## 4. 有限抽样引理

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

这里用到 $2d_0\le2^{3m}$。若 $4|X|\le 2^{d_0}$，则在此尺度可以同时对全部输入固定抽样结果，使每个数都有可用套，危险套数小于 $d_0$。逐尺度固定即可。

对每个输入项，记录在此尺度选的一套可用表的编号和每个块的隔离桶号，费用为 $L(8H)^m$ 种取值。对任意一套表，出现深区命中的块下标集合记为 $P$，若 $|P|\ge m/g$，称为大测试集。一项输入在全部尺度合计产生少于 $sd_0$ 个大测试集。若 $2sd_0\le2^u$，该项可以选择一个长 $gu$ 的下标序列，命中它的每个大测试集。事实上，每批均匀有放回抽 $g$ 次，漏掉一个大测试集的概率至多 $1/2$。独立取 $u$ 批后，所有漏选概率之和小于一。见 [Shell.product](../../formal/PathWeaverFormal/ShellPalette.lean) 与 [ShellTables.hitting](../../formal/PathWeaverFormal/ShellTables.lean)。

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

暂用 $a,b,c,d$ 表示同一块的四个投影向量，它们逐坐标等差。假设满足 (2)，即 $w\le\|b-c\|^2\le Cw$，且 $a,d$ 在同一张表的同一隔离桶中各自选到近中心。对 $d$ 的近中心 $y$，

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

外端点 $a,d$ 所选的套号和全部桶号相同时，取 (2) 给出的尺度，至少 $m/g$ 个块对 $b$ 命中深区。故 $b$ 有一个大测试集 $P$，而且在其**每一个**块上 $b_i\ne c_i$。否则某块上 $a_i=b_i$，但 $a$ 所选的可用套从未对 $a$ 命中深区。这里 $P$ 中的块不必全部满足 (2)。见 [Shell.one_scale](../../formal/PathWeaverFormal/ShellPalette.lean)。

## 6. 只在内侧记录的换进制引理

给定整数 $A\ge0$ 和 $r_0\ge1$，令 $S=2^A,\ p'=2S+1$。假设投影子块的每个坐标都在 $[-B',B']$ 中，且

$$
 2B'<(p')^{r_0}.
$$

对任意这样的整数 $x$，把 $x+B'$ 写成 $r_0$ 位 $p'$ 进制数，每个数位减去 $S$ 得到 $z_j(x)\in[-S,S]$，左侧补零也减去 $S$。这是一一映射。对每个新数位额外记录

$$
 T(z)=(\ell(S+1+z),\ell(S+1-z)).
$$

标签至多 $(A+5)^2$ 种。若 $T(v)=T(w)$，同属一个二进区间的两个正整数 $u,u'$ 满足 $2u-u'\ge1$，分别应用在两侧便得

$$
 |2v-w|\le S,\qquad |2w-v|\le S .
$$

若 $a,b,c,d$ 逐坐标等差，且 $b,c$ 的全部新标签相同，则每个新数位都逐项等差。例如在一个坐标上，$2z_j(b)-z_j(c)+S$ 在 $[0,2S]$ 中。将这些数按权 $(p')^j$ 相加，恰好得到 $2(b+B')-(c+B')=a+B'$。由展开的唯一性，它们就是 $a+B'$ 的数位。另一端同理。写成整数递推时，先由最低位同余和上述范围得到最低位相等，再减去该位、除以 $p'$，可逐位证明。非零中间差由展开的单射性保持。

因此，若在 $nr_0$ 维新向量上已有分离标签，取值数上界为 $(U,V)$，则在原来的 $n$ 维子块上可用

$$
 (U,\ (A+5)^{2nr_0}V).
$$

外侧沿用新向量的外侧标签，内侧在相应的内侧标签上附加全部 $T$。不要求外端点的数位标签相同。见 [Alternating.change_base](../../formal/PathWeaverFormal/Alternating/Radix.lean)。

## 7. 组合一次分桶和换进制

把上节得到的标签记作 $F_i,G_i$，每个投影块一对。在本层，外侧记录所有尺度的套号和桶号，再记每一块的 $F_i$。内侧记录第 4 节所选的下标序列以及这些位置的 $G_i$。假设 $b\ne c$ 的等差数列上，两外端点的外侧标签相同。由第 5 节有一个 $b$ 的大测试集 $P$，其中每个块上都有 $b_i\ne c_i$。若两内端点的内侧标签也相同，两个序列就相同，并且每个被选块都有 $G_i(b_i)=G_i(c_i)$。取序列命中 $P$ 的一个位置 $i$。外端点在它上面的 $F_i$ 也相同，违反子标签的分离性质。

写 $P_0=4^m d_0(8H)^m$。从下一层的取值数上界 $(U,V)$ 得到本层的上界

$$
 \left(P_0^s U^m,\ \left[m(A+5)^{2nr_0}V\right]^{gu}\right). \tag{3}
$$

同一个块的子标签供全部尺度共用。即使某一层的输入有重复向量，仍可把原来的 $N$ 个整数作列表下标，投影和分桶都使用同一个下标集合。见 [Merge](../../formal/PathWeaverFormal/Alternating/Merge.lean) 和 [Palette](../../formal/PathWeaverFormal/Alternating/Palette.lean)。

## 8. 参数与定量估计

取 $k\ge4,\ \lambda=\ell k+1$，$N\le2^{2^{18k}}$。第 2 节的参数取

$$
 p=2^{2^{6k}}+1,\qquad D=2^{12k}.
$$

于是 $p^D\ge N$。先固定切分量 $\lambda\le t\le k$。以 $i$ 表示剩余位长参数，初值 $k$，每次变成 $i'=\max(0,i-t)$。每层都在同一维数 $D$ 上工作。定义

$$
\begin{aligned}
 A_i &=2^{6i}+12k+4,\qquad B_i=2^{A_i},\\
 m&=2^{14+6t},\qquad n=2^{12k-6t},\qquad r_0=2^{6t},\\
 s_i&=2^{6i+8+\lambda},\quad d_0=2^{60k+2},\quad u=128k .
\end{aligned}
$$

显然 $p\le B_k$，$mn=16384D$，$nr_0=D$，$n\ge131072$。输入坐标在 $[-B_i,B_i]$，投影后在 $[-DB_i,DB_i]$。第 6 节取 $A=A_{i'}$，有

$$
 1+12k+A_i<2^{6t}A_{i'},\qquad
 2DB_i<(2B_{i'}+1)^{r_0},
$$

其中用到 $2^{6i}\le 2^{6t}2^{6i'}$。这就允许把每个投影坐标拆成 $r_0$ 个新数位。尺度数满足 $nD(2B_i)^2<2^{s_i}$。又因 $k\le2^\lambda$，$\lambda\le t\le k$，有 $4N\le2^{d_0}$，$2d_0\le2^{3m}$，$2s_i d_0\le2^u$。这些是第 3 至 5 节用到的全部数量条件。见 [Cascade](../../formal/PathWeaverFormal/Alternating/Cascade.lean)。

### 8.1 标签费用

以 $\mathcal A(x)=2^{2^x}$ 计费，费用 $x$ 表示取值数至多 $\mathcal A(x)$。两种标签合并，费用至多增加到较大者加一。把标签重复 $2^a$ 次，费用增加 $a$。由 $H=q^{(1+18C)2^{6k-3t}}$、$\log q=6g+1$ 和 (3)，得

* 全部尺度的分桶标签 $P_0^{s_i}$ 费用至多 $6k+6i+3t+120+2\lambda$。这里 $\log P_0=2m+\log d_0+m(3+\log H)$。
* 一个子块的换进制标签 $(A_{i'}+5)^{2D}$ 费用至多 $12k+20+\lambda$，因为 $\log(A_{i'}+5)=O(k)$，具体地 $A_{i'}+5\le2^{6k}+12k+9\le2^{6k+2}$。
* 全部 $m$ 个子块的外侧标签使子费用增加 $14+6t$。若合并换进制标签后的内侧费用为 $y$，则连同下标记录 $gu$ 个子块的费用至多 $y+30+2\lambda$。这是由 $gu=2^{18}k$ 以及 $\log m=14+6t\le 2^{7+\lambda}$ 得到的。

设尚可用 $j$ 层且 $i\le jt$。可归纳得到外侧和内侧的费用上界

$$
 x(i,j)=
 \begin{cases}
 0 & i=0,\\
 6k+6i+3t+121+2\lambda+15j & i>0 ,
 \end{cases}
 \qquad y(j)=12k+(40+3\lambda)(j+1).
$$

当 $i=0$，外侧常量，内侧直接记整个向量，至多有 $(2B_0+1)^D$ 种取值。否则 $j\ge1$，使用 $i',j-1$ 的归纳结论。若 $i>t$，外侧的子费用增加 $6t$ 正好被 $6i-6i'$ 抵消。若 $i\le t$，子费用为零。加上记录套号桶号与合并费用，均不超过 $x(i,j)$。内侧只需合并换进制标签再付短序列的费用，增加量至多 $40+3\lambda$。见 [Chain](../../formal/PathWeaverFormal/Alternating/Chain.lean)。

### 8.2 优化轮数与换元

令 $a$ 为满足 $a^2\lambda\le k$ 的最大自然数。此时 $a\ge1$。取 $j=a+1$，$t=\min(k,(a+1)\lambda)$，则 $k\le jt$。置

$$
 E=3t+130+2\lambda+(40+3\lambda)(j+1).
$$

根上两侧费用都不超过 $12k+E$。第 2 节的数位标签加平方和费用至多 $12k+4$，因为 $144^D(1+D(p-1)^2)$ 已在预算内。最终

$$
 h(N)\le\mathcal A(12k+E+2),\qquad
 (42+3E)^2\le10^6 k\lambda .
$$

最后一步利用 $42+3E\le1000a\lambda$。这里的具体整数结论见 [Cascade.at_scale](../../formal/PathWeaverFormal/Alternating/CascadeMain.lean)。

给定 $q_0=\ell^2N\ge54$，取 $k=\lfloor q_0/18\rfloor+1$。此时 $N\le\mathcal A(18k)$，$k\le q_0$，$\lambda\le\ell q_0+1$，且 $36k\le2q_0+36$。取 $R=42+3E$，于是

$$
 (\ell h(N))^3\le2^{36k+3E+6}\le 2^{2q_0+R}\le(\ell N)^2 2^R,
$$

完成 (1)。

## 9. 与下界的比较

对 $M=\lceil 2N/3\rceil$，前 $M$ 个数中的每条三项等差数列都能向右延长一项，因而每一色类在这里都没有三项等差数列。故 $M\le h(N)r_3(M)$，其中 $r_3(M)$ 是该区间的最大三项等差数列自由集大小。结合[中心化矩下界](ROTH-CLUSTER.zh-CN.md)得到

$$
 c\left(\frac{\log N}{(\log\log N)^2}\right)^{1/4}
 \le \log h(N)\le
 (\log N)^{2/3}\exp\!\left(O\!\left(\sqrt{\log\log N\log\log\log N}\right)\right).
$$

上下界的整数形式均通过本地 Lean 验证，研究手稿待独立审阅。这一对估计给出 $\gamma=0$，仍未确定 $\log h(N)$ 的增长阶或 $h(N)$ 的常数倍渐近估计。
