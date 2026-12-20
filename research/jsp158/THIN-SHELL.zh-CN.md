# 四项等差数列的三色条件与整数格薄球壳

2026-12-19 · Erdős 第 160 号问题 · 研究手稿

## 1. 结论与来源

令 $[N]=\{0,\ldots,N-1\}$，$h(N)$ 是给 $[N]$ 涂色所需的最少颜色数，条件是每条正公差四项等差数列至少出现三种颜色。以下 $\log$ 取底 $2$，$\ell(x)=\lfloor\log x\rfloor$，$\lambda(x)=\ell(x)+1$，均只对正数使用。本稿证明

$$
\boxed{\log h(N)=O\!\left((\log N)^{3/4}(\log\log N)^{1/4}\right)}.
$$

[Lean 主定理](../../formal/PathWeaverFormal/ThinShellGrowth.lean)为两个不需外部假设的整数不等式。置 $K=2^{80}$。

1. 若 $k\ge512$，$N\le2^{k^4\lambda(k)}$，则 $h(N)\le 2^{K k^3\lambda(k)}$。
2. 若 $\ell(N)\ge512^4\lambda(512)$，则
   $$
   \ell(h(N))^4\le(16K)^4\ell(N)^3(\ell(\ell(N))+1).
   $$

取四次根，利用 $\log h(N)<\ell(h(N))+1$，便得到上面的实数上界。连同 $h(N)\ge1$，它推出 $\gamma=\lim_{N\to\infty}\log h(N)/\log N=0$。第 8 节给出下界及尚存的差距。进一步在内外端点间交替分桶，可得到[指数 $7/10$ 的上界](ALTERNATING.zh-CN.md)。

### 原题

[Erdős 1989 年原文，第 143 页](https://combinatorica.hu/~p_erdos/1989-35.pdf#page=12)询问他和 Freud 提出的分组问题。把 $1,\ldots,N$ 分为 $r$ 个非空组，多大的 $r$ 仍能保证某两个不同组的并里出现四项等差数列？

平移后可用 $[N]$。当 $2\le r\le N$ 时，没有这两个组，等价于每条四项等差数列至少有三色。单色数列也落在某两个不同组的并内。最小合法着色必用完所有颜色，否则可去掉空颜色。再把非单点组逐一拆分，合法性保持。因此有保证当且仅当 $r<h(N)$。当 $N\ge4$ 时，$3\le h(N)\le N$，原题最大组数恰为 $h(N)-1$。小于 $4$ 时没有所求数列，不套用这个最大值公式。见 [PairConflict.original_threshold](../../formal/PathWeaverFormal/PairConflict.lean)。

### 构造的来源

薄球壳构造的目标增长率及外侧选球、内侧检查的思路见 [555tery 的公开研究记录第 32 条](https://github.com/555tery/quandle-orbit-series/issues/135)。该记录将结果列为候选。本稿给出整数格版本，直接证明需要的符号矩阵、格点体积比和有限抽样引理。整个上界可以独立核查，不需要假设这份记录中的结论成立。这里不作首创性声明。

相关的分块选择路线见 [Cinna Davis 等的公开项目](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/)和 [Ahraz Arifuddin、Cinna Davis 的四项版本](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ruzsa-uniform-progressions/erdos-160/colouring.md)。本仓库还提供了[原选择器的证明](GAMMA.zh-CN.md)和[平移取余的多尺度构造](MULTISCALE.zh-CN.md)。本稿的上界不依赖这两份手稿的选择器定理。

## 2. 数位归约

给定 $k\ge512$，以下简写 $\lambda=\lambda(k)$。取

$$
p=2^k+1,\quad D=k^3\lambda,\quad n=k^2,\quad m=16384k\lambda,\quad M=mn=16384D .
$$

当 $N\le2^{k^4\lambda}\le p^D$ 时，每个整数都可写成奇进制 $p$ 的 $D$ 位向量，左侧补零。全程使用欧氏范数，球的参数、步长范围和尺度都以**平方**计。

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

### 3.4 分块与选尺度

取 $W=Dp^2$，对所有数位向量使用引理 1 的同一个矩阵。每个输出坐标绝对值至多 $B=Dp$。把输出依次分成 $m$ 块，每块长 $n$。考虑 $x=c-b\ne0$，$V=\|x\|^2$，$T=nV$。令 $E_i$ 为 $(Ax)$ 第 $i$ 块的范数平方。取

$$
g=2048,\qquad C=2^{40},\qquad s=32k .
$$

存在 $w=2^z$，$0\le z<s$，使得至少 $m/g$ 个块满足

$$
w\le E_i\le Cw. \tag{1}
$$

事实上，若 $E_i<T/131072$，该块有 $(Ax)_j^2\ge V/128$ 的行少于 $n/1024$。全部这类行至少有 $mn/512$ 个，所以至少 $m/1024$ 个块有 $E_i\ge T/131072$。又因 $\sum_i E_i\le1024mT$，至多 $m/4096$ 个块有 $E_i\ge4194304T$。由于 $131072\le n\le T\le nDp^2<2^{32k}$，可取 $131072w\le T<262144w$ 的二进尺度。两项计数合并即得 (1)。见 [Spread.block_band](../../formal/PathWeaverFormal/Spread.lean)。

## 4. 一块中的薄球壳

在任一固定尺度 $w$，取

$$
q=2^{6g+1},\quad J=(1+18C)k,\quad H=q^J .
$$

### 4.1 同时控制内外体积

在 $0\le r\le n+J$ 的整数中取一个使 $V_n(rw)/q^r$ 最大的 $r$，记 $Y=V_n(rw)>0$。必有 $r\le n$。否则由 3.3 的体积比和 $q\ge16$，

$$
V_n(rw)\le3^nV_n(\lfloor r/2\rfloor w)
<q^{r-\lfloor r/2\rfloor}V_n(\lfloor r/2\rfloor w),
$$

与最大性矛盾。把所有候选中心取在整数盒 $[-B-(r+J)w,B+(r+J)w]^n$ 内，记其大小为 $Z$。对每个输入块 $v\in[-B,B]^n$，中心 $y$ 按如下三个条件计数。

| 条件 | 距离限制 | 中心个数 |
|---|---|---|
| 近 | $\|v-y\|^2\le rw$ | $Y$ |
| 深 | $\|v-y\|^2+w\le rw$ | 至多 $Y/q$ |
| 扩张 | $\|v-y\|^2\le(r+J)w$ | 至多 $HY$ |

这些平移后的球全部落在候选盒内。后两项直接比较最大点与 $r-1,r+J$，若 $r=0$ 则深区为空。见 [LatticeBalls.good_radius](../../formal/PathWeaverFormal/LatticeBalls.lean)。

### 4.2 一个块的随机表

在候选中心列表中补入空记号，使长度为 $4HYZ$。空记号不满足任何距离条件。一张表有 $8H$ 个桶，每个桶独立抽取 $Z$ 次，每次均从补齐的列表中等概率有放回地抽取。对输入块 $v$，若一个桶中某一次抽到近中心，其他各次都没有抽到扩张区的中心，就称此桶对 $v$ 隔离。满足这一条件的特殊位置唯一。单桶隔离概率至少为

$$
Z\cdot\frac{1}{4HZ}\left(1-\frac1{4Z}\right)^{Z-1}\ge\frac1{8H}.
$$

因此至少有一个隔离桶的概率不小于 $1/2$。表中任一位置抽到深区中心的概率合计至多 $8HZ\cdot(4qHZ)^{-1}=2/q$。称整表存在隔离桶且全表无深区命中时为可用，则一表可用的概率至少为 $1/4$。见 [IsolatedSamples.prob](../../formal/PathWeaverFormal/IsolatedSamples.lean)。

### 4.3 为什么外端点同桶会暴露内端点

暂用 $a,b,c,d$ 表示同一块的四个投影向量，它们逐坐标等差。假设满足 (1)，即 $w\le\|b-c\|^2\le Cw$，且 $a,d$ 在同一张表的同一隔离桶中各自选到近中心。对 $d$ 的近中心 $y$，

$$
\begin{aligned}
k\|a-y\|^2
&\le(k+1)\|d-y\|^2+9k(k+1)\|b-c\|^2\\
&\le ((k+1)r+9k(k+1)C)w\\
&\le k(r+J)w .
\end{aligned}
$$

首行由 $a-d=3(b-c)$ 及平方非负得到，末行使用 $r\le n=k^2$。故该中心也在 $a$ 的扩张区，因隔离性，两端选中的抽取位置相同，中心相同。此时等差关系给出

$$
3\|b-y\|^2+6\|b-c\|^2=2\|a-y\|^2+\|d-y\|^2\le3rw.
$$

于是 $y$ 落入 $b$ 的深区。见 [ShellGeometry](../../formal/PathWeaverFormal/ShellGeometry.lean)。

## 5. 对全部输入固定抽样结果

### 5.1 每个尺度的外侧标签

把 $m$ 个块的独立随机表合为一套。对一个数 $x$，若每块都可用，称该套可用。若至少 $m/g$ 个块出现深区命中，称该套危险。对固定 $x$，一套可用的概率至少 $4^{-m}$。一套危险的概率至多

$$
2^m(2/q)^{\lceil m/g\rceil}\le2^{-5m},
$$

因为可以枚举命中块的子集，再利用独立性。

令 $d_0=4k^4\lambda$，$L=4^m d_0$，每个尺度独立抽 $L$ 套。一个数找不到可用套的概率至多 $2^{-d_0}$，分成 $d_0$ 批、每批 $4^m$ 套即可。它有至少 $d_0$ 套危险的概率至多

$$
(L 2^{-5m})^{d_0}\le2^{-d_0},
$$

这里用到 $2d_0\le2^{3m}$。又 $4N\le 2^{d_0}$，故在此尺度可以同时对全部 $N$ 个数固定抽样结果，使每个数都有可用套，危险套数小于 $d_0$。逐尺度固定即可。

每个数在每一尺度选择一套可用表，并逐块选择一个隔离桶。只记录所选的套号和各块桶号，取值数至多 $L(8H)^m$。表本身是全体数共用的固定数据，无需写入颜色。见 [ShellTables.batch](../../formal/PathWeaverFormal/ShellTables.lean) 和 [Shell.one_scale](../../formal/PathWeaverFormal/ShellPalette.lean)。

### 5.2 跨尺度共用的内侧检查

对数 $x$，枚举它在所有尺度下的危险套。每套都给出一个块下标集合 $P$，由其中出现深区命中的全部块组成。共有少于 $sd_0$ 个这样的集合，每个至少有 $m/g$ 个元素。

取 $u=16\lambda$，可为 $x$ 选定一个长 $gu$ 的块下标列表，命中每个这样的集合。事实上，每批均匀有放回抽 $g$ 次，漏掉一个集合的概率至多 $1/2$。独立取 $u$ 批后由 $2sd_0\le2^u$ 得到断言。记录此列表以及每个选中块的全部 $n$ 个投影坐标，取值数至多

$$
[m(2B+1)^n]^{gu}.
$$

同一矩阵在所有尺度下共用，因此这一项只支付一次。各项选择都可在定义着色前固定，每个数仅根据自身数据选取。见 [ShellTables.hitting](../../formal/PathWeaverFormal/ShellTables.lean) 和 [Shell.palette](../../formal/PathWeaverFormal/ShellTransfer.lean)。

### 5.3 合法性

若有至多两色的四项等差数列，依第 2 节只需处理 ABBA。取 3.4 的尺度。外端点 $a,d$ 的外侧标签相同，故共用可用套且逐块使用相同的桶。由 4.3，满足 (1) 的每一块均在这套表中对内端点 $b$ 出现深区命中。这套表因此对 $b$ 危险。

$b$ 的列表必命中该套对应的某个块 $i$。内端点 $b,c$ 同色，所记录的投影块完全相同。由逐坐标等差，同一块上 $a=b$ 也成立。于是 $a$ 在所选可用套的这一块也命中深区，矛盾。注意 $i$ 本身可以不满足 (1)。所需性质是它对 $b$ 命中深区，这对整个 $P$ 都成立。

## 6. 颜色预算和换元

八标签版本的总颜色数至多

$$
8^D(1+D(p-1)^2)\big[L(8H)^m\big]^s
\big[m(2B+1)^n\big]^{gu}.
$$

下面分别给出各项二进对数的上界。记 $U=(6g+1)(1+18C)$，则 $\log H=Uk$。由 $\lambda\le 2k$，$k<2^\lambda$，$\lambda\le k+1$，有

$$
\log D\le10k,\quad \log m\le34k,\quad
\log(2B+1)\le14k,\quad\log d_0\le8\lambda .
$$

这些粗界也给出前文用到的 $nDp^2<2^{32k}$、$2d_0\le2^{3m}$、$2sd_0\le2^u$。三部分的开销分别不超过

* 数位标签和平方和用 $16 k^3\lambda$ 位。
* 外侧标签用 $32(32768+8+16384(3+U))k^3\lambda$ 位。
* 内侧列表用 $48\cdot2048\cdot16 k^3\lambda$ 位。

三项系数总和小于 $2^{80}$，把八标签换成上文自证的 $144$ 标签也只增加不到 $5D$ 位。由此得到第一个整数不等式。

令 $X=\ell(N)\ge512^4\lambda(512)$。取 $j\ge512$ 使 $j^4\lambda(j)\le X<(j+1)^4\lambda(j+1)$。用 $k=j+1$ 的着色。由于 $j+1\le2j$，$\lambda(j+1)\le2\lambda(j)$，有

$$
\ell(h(N))\le16K j^3\lambda(j),\qquad
(j^3\lambda(j))^4=(j^4\lambda(j))^3\lambda(j)\le X^3(\ell(X)+1).
$$

这就是第二个整数不等式。对应 [ThinShellGrowth.at_scale 和 logarithmic](../../formal/PathWeaverFormal/ThinShellGrowth.lean)。实数大 $O$ 记号和极限换算属于纸笔推论。存在性构造允许很大的公共表，没有给出实际高效的着色算法。

## 7. 全局冲突图与分数覆盖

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

## 8. 下界来源和未解之处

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
