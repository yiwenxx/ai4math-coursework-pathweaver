# 整数多项式投影、路径分组与四项等差数列着色

2026-12-20 · Erdős 第 160 号问题 · 研究手稿 · 待独立审阅

## 1. 结论

记 $\log=\log_2$，令 $\ell x=\lfloor\log x\rfloor$，上标 $\ell^j$ 表示迭代。设 $h(N)$ 为给 $\{0,\ldots,N-1\}$ 着色所需的最少颜色数，要求每条正公差四项等差数列至少有三色。本文证明

$$
\boxed{\log h(N)\le(\log N)^{2/3}
 \exp\!\left(O\!\left((\log\log N)^{1/3}(\log\log\log N)^{2/3}\right)\right)} .
$$

更具体地，[Batches.logarithmic](../../formal/PathWeaverFormal/Alternating/Batches/Main.lean) 给出的整数形式为，当 $\ell^2N\ge270$ 时，存在自然数 $R$ 满足

$$
 R^3\le4096000000\,\ell^2N\,(\ell^3N+1)^2,\qquad
 (\ell h(N))^3\le(\ell N)^2\,2^R. \tag{1}
$$

式 (1) 通过本地 Lean 验证。取立方根并用 $\log h(N)<\ell h(N)+1$ 即得实数上界。该误差项中的指数为 $o(\sqrt{\log\log N})$，改进了[整条路径抽样](ROUTES.zh-CN.md)的次要因子。

### 原题

[Erdős 1989 年原文第 143 页](https://combinatorica.hu/~p_erdos/1989-35.pdf#page=12)问，最多分成多少个非空组仍能保证某两个不同组的并集包含四项等差数列。对 $N\ge4$ 答案是 $h(N)-1$。因为组数至少为二时，某条数列至多两色恰好表示存在这样的两组，包括数列只用一色的情形。最小合法着色没有空颜色，拆分色类仍合法，所以超过该阈值后直到 $N$ 组都存在反例。平移一个单位不影响等差关系。参见 [PairConflict.original_threshold](../../formal/PathWeaverFormal/PairConflict.lean)。

### 证明思路和来源

先用数位标签和平方和，把问题化为排除逐坐标等差的 ABBA。对四个向量 $a,b,c,d$，我们分别构造标签 $F,G$，要求 $b\ne c$ 时不能同时有 $F(a)=F(d)$ 和 $G(b)=G(c)$。称这样的两个标签能分离输入。最终把两侧标签合为一种颜色。

本文采用[整数格薄球壳证明](THIN-SHELL.zh-CN.md)的正向分桶。薄球壳的出发点可见 [555tery 的公开研究记录第 32 条](https://github.com/555tery/quandle-orbit-series/issues/135)。分块选择的早期路线参见 [Arifuddin 和 Davis 的四项版本](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ruzsa-uniform-progressions/erdos-160/colouring.md)。本文不作优先权声明。

本文在每层用整数多项式的值作投影，把少量冗余分摊到整组。对每个投影块单独挑选尺度，保证标记准确反映该块是否有差异。关键在组与组之间的处理。对一批抽中的路径，只要恰有一条标记路径，就能把所有下一组答案相加，其余路径的贡献在比较两端时相消。这样下一组的标签长度只计一次。以下给出完整推导。

## 2. 数位归约

取奇整数 $p\ge3$，设 $N\le p^D$，把 $\{0,\dots,N-1\}$ 中各数写成 $D$ 位向量，左侧补零。全程使用欧氏范数，球的参数、步长范围和尺度都以**平方**计。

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

## 3. 用多项式值分块

设 $D=nr$。将一个 $D$ 维整数向量 $x$ 写成 $n$ 行、$r$ 列的数组。对 $0\le i<m$，定义第 $i$ 个投影块

$$
 Y_i(x)_j=\sum_{v=0}^{r-1}x_{j,v}i^v,\qquad 0\le j<n.
$$

若输入各坐标的绝对值至多为 $B$，则输出坐标的绝对值至多为 $B'=(m+1)^rB$，可按多项式的嵌套求值递推。整张映射保持四项等差。当 $x\ne y$ 时，取差值的一行，其至少有一个非零系数。用 $X-i$ 逐根作综合除法，非零次数至多 $r-1$ 的多项式至多有 $r-1$ 个不同整数根。故若 $m+gr\le gm$，则至少 $m/g$ 个块满足 $Y_i(x)\ne Y_i(y)$。此处不要求这些差异大小接近。见 [Polynomial](../../formal/PathWeaverFormal/Alternating/Batches/Polynomial.lean)。

用全部整数尺度 $w=2^e$，$0\le e<s$，其中 $n(2B')^2<2^s$。设 $C=2^{41}$。对每一对不同的块向量 $v,v'$，存在一个该块自己的尺度，满足

$$
 w\le\|v-v'\|^2\le Cw. \tag{2}
$$

球壳标签会用到以下体积估计。令 $V_n(u)$ 为平方范数不超过 $u$ 的 $n$ 维整数向量数。对整数 $z\ge2,w\ge1$，

$$
 V_n(zw)\le3^n V_n(\lfloor z/2\rfloor w).
$$

事实上把各坐标除以二向零取整，平方范数至多是原来的四分之一，每个输出至多有 $3^n$ 个原像。

## 4. 有限抽样引理

固定尺度 $w=w_e$。在每个块上准备大小为 $Z$ 的候选中心列表。对每个块向量 $v$，定义三个中心集，分别称为近区、深区和扩张区。这里的“近”只表示可供选择。假设近区包含在扩张区中，共同的整数 $q\ge16$ 和正整数 $H,Y$ 满足

$$
\#\text{近区}=Y,\qquad \#\text{深区}\le Y/q,\qquad \#\text{扩张区}\le HY.
$$

在候选中心列表中补入空记号，使长度为 $4HYZ$。空记号不满足任何距离条件。一张表有 $8H$ 个桶，每个桶独立抽取 $Z$ 次，每次均从补齐的列表中等概率有放回地抽取。对输入块 $v$，若一个桶中某一次抽到近中心，其他各次都没有抽到扩张区的中心，就称此桶对 $v$ 隔离。满足这一条件的特殊位置唯一。单桶隔离概率至少为

$$
Z\cdot\frac{1}{4HZ}\left(1-\frac1{4Z}\right)^{Z-1}\ge\frac1{8H}.
$$

因此至少有一个隔离桶的概率不小于 $1/2$。表中任一位置抽到深区中心的概率合计至多 $8HZ\cdot(4qHZ)^{-1}=2/q$。称整表存在隔离桶且全表无深区命中时为可用，则一表可用的概率至少为 $1/4$。见 [IsolatedSamples.prob](../../formal/PathWeaverFormal/IsolatedSamples.lean)。

### 4.1 让一张固定的表覆盖大部分输入

引入正整数 $p_0$ 和 $Q=2^{p_0}$。独立重复 $r_0'=4(p_0+1)$ 张表，选取 $q$ 使 $4Qr_0'\le q$。称一个块向量合格，如果至少一张表可用，且全部表中均无深区命中。称该块触发，如果至少一张表中有深区命中。于是对固定输入，

$$
 \Pr(\text{不合格})\le(3/4)^{r_0'}+2r_0'/q\le 1/Q .
$$

对任意输入子列表 $Y$，由平均值原理，可固定这些表，使不合格条目数至多 $|Y|/Q$。对合格点选取一张可用表及一个隔离桶，将两个编号记作标签，取值数至多 $r_0'(8H)$。对其余点标签可任取。触发条件只依赖块向量和这些表，定义在全部输入上，包含 $Y$ 外的点。见 [Outpost](../../formal/PathWeaverFormal/Alternating/Outpost.lean)。

## 5. 正向分桶

假设 $n=h_0^2$。在固定的尺度 $w$，取

$$
J=(1+18C)h_0,\qquad H=q^J.
$$

在 $0\le r\le n+J$ 的整数中取一个使 $V_n(rw)/q^r$ 最大的 $r$，记 $Y=V_n(rw)>0$。必有 $r\le n$。否则由 第 3 节的体积比和 $q\ge16$，

$$
V_n(rw)\le3^nV_n(\lfloor r/2\rfloor w)
<q^{r-\lfloor r/2\rfloor}V_n(\lfloor r/2\rfloor w),
$$

与最大性矛盾。把所有候选中心取在整数盒 $[-B'-(r+J)w,B'+(r+J)w]^n$ 内，记其大小为 $Z$。对每个输入块 $v\in[-B',B']^n$，中心 $y$ 按如下三个条件计数。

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

对任意有限输入列表 $X$ 和子列表 $Y$，在 $sm$ 个块与尺度的组合上分别固定表，使各自的不合格数至多为 $|Y|/Q$。合并所有外侧标签，取值数至多 $(8r_0'H)^{sm}$。全部测试合格的点称为本层合格，不合格的条目数至多 $sm|Y|/Q$。

令 $S(b)$ 由所有至少一个尺度触发的块组成。若 $a,b,c,d$ 向量等差且 $b\ne c$，$a,d$ 都合格且外侧标签相同，则

$$
 S(b)=\{i:Y_i(b)\ne Y_i(c)\}.
$$

右侧每个块由 (2) 和本节几何论证在其相应尺度触发。若块相等，该块上的四个向量都相等，触发与 $a$ 的合格性矛盾。为保证在任意输入上都有足够多的标记，若 $|S(b)|<m/g$，就用所有块替代 $S(b)$。第 3 节保证上述等式适用时无需替代。见 [Track.detect 和 Track.project](../../formal/PathWeaverFormal/Alternating/Batches/Track.lean)。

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

## 7. 分组与相消

以下标签永远是其所在节点的向量的函数。若不同输入在该节点给出相同向量，它们在该节点的回答也相同。这一点对跨组相加很重要。

### 7.1 一组内部

一层由第 3 至 5 节的投影与分桶、第 6 节的换进制组成。沿 $j$ 层往下，每条路径 $\pi$ 给出末端向量 $Y_\pi(x)$。对每条路径，先固定内侧记录 $I_\pi(x)$，包括该路径上每次换进制的全部进位标签。

给定任意输入列表，可以为各节点选择第 4 节的表，以节点所收到的输入列表为准，投影后相同的向量仍计重。外侧记录全部节点的标签。只有在所有节点都合格的点才算合格，各处损失相加。用 $U,V,W,G,R$ 分别表示外侧标签取值数上界、单条路径的进位记录取值数上界、路径数、标记比例的倒数上界、不合格比例乘 $Q$ 的上界。对每个内点 $b$，把沿途每次选择的子块均在对应 $S$ 中的路径标记，至少有 $W/G$ 条，其中 $W=m^j,G=g^j$。

若 $a,b,c,d$ 向量等差且 $b\ne c$，两外端点合格、外侧记录相同，则对于进位记录 $I_\pi(b)=I_\pi(c)$ 的路径，

* 若在 $b$ 处标记了 $\pi$，则四个末端向量等差，且 $Y_\pi(b)\ne Y_\pi(c)$。
* 若在 $b$ 处没有标记 $\pi$，则 $Y_\pi(b)=Y_\pi(c)$。

第一条逐层应用第 5、6 节。第二条在第一个未标记处用第 5 节得到两内端点的块向量相同，之后相同的输入得到相同的输出。这里没有假定未查询的路径上进位正确。见 [Track.Tracked](../../formal/PathWeaverFormal/Alternating/Batches/Track.lean) 和 [Compose](../../formal/PathWeaverFormal/Alternating/Batches/Compose.lean)。

### 7.2 恰好命中一条路径

取正整数 $G\le 2^h$。考虑任意标记比例 $p\ge1/G$。从 $0,\ldots,h$ 中等概率选择 $e$，再独立均匀有放回抽 $2^e$ 条路径。恰好有一个抽样位置命中标记的概率至少为 $1/(8(h+1))$。

取满足 $4\cdot2^e p\ge1$ 的最小 $e$。若 $e=0$ 则单抽命中概率至少为 $1/4$。否则 $n'=2^e$ 满足 $1/4\le n'p<1/2$，故恰好命中一次的概率为

$$
 n'p(1-p)^{n'-1}\ge n'p(1-n'p)\ge1/8.
$$

抽中这个 $e$ 的概率为 $1/(h+1)$。为编码统一长度的随机种子，可为短抽样补足未用的坐标，故共需 $(h+1)W^{2^h}$ 种编号。见 [Isolation](../../formal/PathWeaverFormal/Alternating/Batches/Isolation.lean) 与 [Index](../../formal/PathWeaverFormal/Alternating/Batches/Index.lean)。

### 7.3 连接下一组

现在对整棵树递归。给定向量盒，先为每个输入向量 $x$ 和问题编号 $l\in[W']$ 确定一个内侧答案 $J(x,l)$，取值为 $0,\ldots,V'-1$。然后对任何输入列表固定外侧表，给出外侧标签、合格点和每个 $b$ 的问题集 $P(b)$。外侧取值至多 $U'$ 种，不合格比例至多 $R'/Q$，且 $|P(b)|\ge W'/G'$。要求当 $a,b,c,d$ 等差、$b\ne c$ 且两外端点合格并具有相同外侧标签时，对任意 $l\in P(b)$ 都有 $J(b,l)\ne J(c,l)$。叶子处取一个问题，用向量本身作答案，外侧取常量，所有点合格。

在前面接入参数为 $U,V,W,G,R$ 的一组。在每个末端，用该末端的输入列表重新选择后续外侧表，内侧答案已统一固定。令问题由 7.2 节的抽样编号和一个后续问题 $l$ 组成，抽出的路径依次为 $\pi_1,\ldots,\pi_{2^e}$。新内侧答案保存

$$
 (I_{\pi_i}(x))_{i=1}^{2^e},\qquad
 \sum_{i=1}^{2^e}J(Y_{\pi_i}(x),l).
$$

问题入选的条件是抽样恰好命中一条标记路径 $\pi_{i_0}$，且 $l$ 属于该末端的 $P(Y_{\pi_{i_0}}(b))$。均匀抽取问题时，入选比例至少为 $1/(8(h+1)G')$。若两个内侧答案相同，第一项保证可用 7.1 节。对 $i\ne i_0$，两内端点的末端向量相同，所以和中的对应项相消。对 $i=i_0$，下一组的条件成立，余下的两项必须不同，矛盾。特别地，多次抽到同一条标记路径不算成功。

因此按照 7.1 节的顺序，整棵树的五个参数可以取为

$$
 \left(U(U')^W,\quad V^{2^h}(2^hV'+1),\quad
 (h+1)W^{2^h}W',\quad 8(h+1)G',\quad R+WR'\right). \tag{3}
$$

这里的 $V'$ 只出现一次。见 [Sum.distinguish](../../formal/PathWeaverFormal/Alternating/Batches/Sum.lean) 和 [Link.Tracked.link](../../formal/PathWeaverFormal/Alternating/Batches/Link.lean)。

### 7.4 从问题集到分离标签

设最终参数为 $U,V,W,G,R$ 且 $2R\le Q$。对完整输入列表选一轮外侧表，再逐轮对尚不合格的点选表，每轮至少减半。若列表长度至多 $2^{d_0}/4$，则 $d_0$ 轮必能覆盖全部输入。各点选自己合格的一轮，在外侧记录轮次和标签。内侧答案在所有轮次中相同。

每个内点 $b$ 面对至多 $d_0$ 个相对大小至少为 $1/G$ 的问题集。取 $2d_0\le2^u$。均匀有放回抽 $Gu$ 个问题，漏掉任一固定集合的概率至多 $(1-1/G)^{Gu}\le2^{-u}$。故对 $b$ 可以固定一串问题，命中全部集合。内侧记录这串问题的编号及答案。若两外端点标签相同，它们所选轮次相同，再用内点 $b$ 的问题串命中该轮的问题集，即可分开 $b,c$。标签数分别至多

$$
 d_0 U,\qquad (WV)^{Gu}. \tag{4}
$$

见 [Bundle.pairing](../../formal/PathWeaverFormal/Alternating/Bundle.lean)。

## 8. 参数核算

设 $k\ge16,\ N\le2^{2^{18k}}$。用 $\lambda=\ell k+1$，取 $t=\lfloor(k/\lambda)^{1/3}\rfloor+1,\ T=t\lambda$，故

$$
 \lambda\le T\le k,\qquad k\le t^2 T,\qquad T^3\le8k\lambda^2 .
$$

这里 $t=2$ 时用 $2\lambda\le k$，$t\ge3$ 时用 $t\le(t-1)^3$。取层数 $a=\lceil k/T\rceil\le t^2$，分成至多 $t$ 组，每组至多 $t$ 层。参数 $i$ 从 $aT$ 到 $0$，每层减去 $T$。置

$$
\begin{aligned}
 D&=2^{12k},\quad p=2^{2^{6k}}+1,\quad r=2^{6T},\quad n=D/r,\\
 m&=r+\lfloor r/(4t)\rfloor,\quad g=16t,\quad h=6T,\\
 A_i&=2^{6i}+2^{12T},\qquad B_i=2^{A_i},\qquad s_i=2^{6i+20T},\\
 Q&=2^{256k},\qquad q=2^{768k+1},\qquad r_0'=4(256k+1),\\
 d_0&=2^{60k+2},\qquad u=128k.
\end{aligned}
$$

这里 $r$ 是投影所用的系数个数，$\sqrt n=2^{6k-3T}$。有 $N\le p^D$、$p\le B_{aT}$、$4N\le 2^{d_0}$、$2d_0\le2^u$ 和 $4Qr_0'\le q$。

由 $8t\le r$ 得 $g(m-r)\ge m$。对 $j\le t$，

$$
 2^{6jT}\le m^j\le 2^{6jT+1},\qquad g^j\le2^{6T}.
$$

第一式的上界可按 $j$ 归纳证明 $2t\,m^j\le(2t+j)r^j$。第二式用 $\log(16t)\le4+\lambda$。见 [Sizes](../../formal/PathWeaverFormal/Alternating/Batches/Sizes.lean)。

每层第 3 节的放大量满足 $(m+1)^r\le2^{2^{12T}}$。这是因为 $m+1\le2^{6T+2}$，且 $6T+2\le 2^{6T}$。利用 $k\le2^T$ 及 $2^{6(i+T)}=r2^{6i}$，得到

$$
 n(2(m+1)^r B_i)^2<2^{s_i},\qquad
 2(m+1)^r B_{i+T}<(2B_i+1)^r.
$$

前者保证尺度足够，后者保证从 $i+T$ 到 $i$ 的换进制正确。每个块拆成 $nr=D$ 个新数位。

### 8.1 组内费用

用 $\mathcal A(x)=2^{2^x}$ 表示取值数上界，称相应费用为 $x$。两个标签合并费用至多为较大者加一，重复 $2^y$ 次的费用增加 $y$。第 5 节中 $\log H=(768k+1)(1+18C)2^{6k-3T}$。以 $i$ 为层的起始参数，则该层的外侧标签数 $(8r_0'H)^{s_i m}$ 和一条路径上的进位标签数分别满足费用上界

$$
 L_i=6k+6i+200T,\qquad M=12k+20T .
$$

前者代入 $s_i,m$ 并使用 $\lambda\le T$ 即得。后者使用第 6 节的 $(A_{i-T}+5)^{2D}$ 和 $i\le2k$。不合格比例乘 $Q$ 至多 $s_i m\le 2^{6i+28T}$。见 [Layer](../../formal/PathWeaverFormal/Alternating/Batches/Layer.lean)。

从 $i+jT$ 到 $i$ 的 $j$ 层，置 $P=j m^j$。由于 $m\ge 2^{6T}$，每层在全部节点上的外侧标签数至多 $\mathcal A(L_i)^{m^j}$。合在一起，外侧标签数至多 $\mathcal A(L_i)^P$。同理，总不合格比例乘 $Q$ 至多 $P2^{6i+28T}$。每条路径进位记录至多 $\mathcal A(M)^j$ 种。因此以 $v=i+jT$ 记起始参数，组参数可取

$$
 U=\mathcal A(6k+6v+202T),\quad V=\mathcal A(12k+21T),\quad
 W=m^j,\quad G=2^{6T},\quad R=2^{6v+30T}.
$$

证明中只在整组末尾应用 $m^j\le2^{6jT+1}$，见 [Run](../../formal/PathWeaverFormal/Alternating/Batches/Run.lean)。

### 8.2 组间费用

把树从叶子往上合并。对起点为 $i$、尚有 $l$ 组的树，使用以下界，

$$
\begin{aligned}
 U&\le\mathcal A(6k+6i+202T+2l),\\
 V&\le\mathcal A(12k+30T+3l),\\
 W&\le\mathcal A(20T+l),\\
 G&=(8(6T+1))^l,\qquad R\le2^{6i+30T+2l}.
\end{aligned}
$$

叶子的内侧答案取值数至多 $(2B_0+1)^D$，满足上式。归纳地，若子树从 $i$ 开始，接入一组 $j$ 层后，起点变为 $i+jT$。代入 (3)，外侧子树重复至多 $2^{6jT+1}$ 次，另付一位费用合并标签。损失同样乘这个重复数，再与组内损失相加。进位记录的费用增加 $6T$ 到 $12k+27T$，而 $2^{6T}V'+1$ 的费用至多为 $12k+30T+3l+2$，合并后仍满足新上界。又因 $jT\le2k$，$m^j$ 的费用至多 $7+\lambda$，故 $(6T+1)(m^j)^{2^{6T}}$ 的费用不超过 $20T$。这就验证了全部归纳式。见 [Bound](../../formal/PathWeaverFormal/Alternating/Batches/Bound.lean)。

根处取 $l=t,i=aT$，有 $2R\le Q$。由 $8(6T+1)\le64k$ 得 $G\le2^{8T}$。代入 (4) 并用 $k\le aT\le k+T$，两种标签的费用都至多 $12k+220T$。第 2 节中数位标签和能量的费用至多 $12k+4$，总计

$$
 h(N)\le\mathcal A(12k+220T+2).
$$

见 [Scale](../../formal/PathWeaverFormal/Alternating/Batches/Scale.lean)。最后令 $q_0=\ell^2N\ge270$，$k=\lfloor q_0/18\rfloor+1$，重新记 $R=42+660T$。此时 $k\ge16$、$N\le\mathcal A(18k)$，故

$$
 R^3\le(800T)^3\le4096000000\, q_0(\ell q_0+1)^2,\qquad
 (\ell h(N))^3\le2^{36k+660T+6}\le2^{2q_0+R}\le(\ell N)^2\,2^R.
$$

这就得到 (1)。

## 9. 与下界的比较

对 $M=\lceil 2N/3\rceil$，前 $M$ 个数中的三项等差数列都可以向右延长一项，所以任一色类在这里都没有三项等差数列。由[联合能量与中心化张量矩的下界](ROTH-CLUSTER.zh-CN.md)，

$$
 c\left(\frac{\log N}{(\log\log N)^2}\right)^{1/4}
 \le\log h(N)\le
 (\log N)^{2/3}\exp\!\left(O\!\left((\log\log N)^{1/3}(\log\log\log N)^{2/3}\right)\right).
$$

[包含型网格选择器的幂次下界](RESERVOIR.zh-CN.md)约束的是另一类构造。这里的测试由球壳标签和进位记录共同决定，不能只按查询了多少坐标来比较。以上整数不等式足以推出 $\gamma=0$，尚无匹配的精细渐近界。
