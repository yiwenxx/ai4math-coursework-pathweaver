# 四项等差数列三色问题的多项式指数为零

2026-12-19 · JSP-000158 / Erdős #160

令 $h(N)$ 为给 $[0,N)$ 的整数着色，使每条非常值四项等差数列至少出现三色所需的最少颜色数。平移一位即得 $[1,N]$ 上的版本。本文证明

$$
1\le h(N)\le \exp\!\left(O\!\left(\frac{\log N}{\log\log N}\right)\right),
\qquad \boxed{\lim_{N\to\infty}\frac{\log h(N)}{\log N}=0}.
$$

这确定了多项式指数，未确定更细的增长阶。

## 来源与验证范围

核心的双侧选择引理及分块方法来自 [Cinna Davis](https://itsdavis.com/) 的 solved-conjectures 项目中公开的[着色证明](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ruzsa-uniform-progressions/coloring.md)。[项目说明和署名](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/ruzsa-uniform-progressions) 记载了 OpenAI Codex 和 Claude 的贡献，以及 Deng、Tidor、Zhao 和 Shi、Dong 的工作。原证明处理更长的等差数列，取跨度 $H=3$ 即够用。该项目提供[外部 Lean 定理](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/RuzsaUniform.lean)和[验证记录](https://github.com/1337isnot1337/solved-conjectures/blob/main/docs/verification/ruzsa-uniform-20261213/receipt.json)，并注明未经独立数学评审。本次没有在本地重编译外部项目。

下文给出完整的四项证明。这里把所有能量阈值合并进一个布尔格，用一次选择得到 $k^{28}$ 位的构造。第 3 节给出可独立阅读的常数标签证明。[本地 Lean 文件](../../formal/PathWeaverFormal/BlockSelector.lean) 复用仓库已有的八标签版本，验证了在给定有序网格选择器时的分块着色、稀疏编码与有限预算。[本地选择器证明](../../formal/PathWeaverFormal/GridSelection.lean)使用确定性定向标签和整数计数。[SubpolynomialGrowth](../../formal/PathWeaverFormal/SubpolynomialGrowth.lean) 已经去除选择器假设，并证明任意固定正整数 $b$ 均有 $h(N)^b\le N$ 最终成立。实数极限由此直接推出。[多尺度取余](MULTISCALE.zh-CN.md)与[整数格薄球壳](THIN-SHELL.zh-CN.md)给出更强的上界。

## 1. 双侧选择

固定整数 $k\ge 2$，令

$$
U=k^{30},\quad D=k^{25},\quad l=5k^{20},\quad t=k^{15}.
$$

**引理。** 对 $[U]$ 的每个子集 $A$，可以预先指定至多 $10D$ 个位置 $T(A)$，使得只要 $A\subseteq B$ 且 $|B\setminus A|\ge2D$，便有

$$
(B\setminus A)\cap(T(A)\cup T(B))\ne\varnothing .
$$

关键在于两端独立选取。构造 $T(A)$ 时并不知道它将与哪个 $B$ 比较。

**证明。** 固定上限 $u,v\ge0$，$u+v=U-D$。我们先同时对所有 $|X|\le u$、$|Y|\le v$ 指定长度为 $l$ 的列表 $L(X),R(Y)$。要求左表避开 $X$、右表避开 $Y$，并且不能同时有 $L(X)\subseteq Y$ 和 $R(Y)\subseteq X$。列表可重复，包含表示每一项都落入指定集合。

取一个完全二分图，左右顶点数分别为 $M(u),M(v)$，其中

$$
M(z)=2^tU\left(1+\left\lfloor(U/(U-z))^l\right\rfloor\right).
$$

每个顶点独立抽取 $l$ 个均匀随机位置，所有边独立等概率定向，且与列表独立。对固定 $X$，右侧有至少 $t$ 个列表完全落入 $X$ 的概率至多为

$$
\binom{M(v)}t(u/U)^{lt}
\le \left[2^{t+1}U\left(\frac{u}{U-v}\right)^l\right]^t
\le [2^{t+1}Ue^{-Dl/U}]^t
\le e^{-2U}.
$$

这里 $Dl/U=5t$，$t^2=U$，且 $(t+1)\log 2+30\log k\le3t$，后者由 $30k\le k^{15}$ 得到。

固定未发生此坏事件的右侧列表。每个左侧顶点以至少 $2^{1-t}(1-u/U)^l$ 的概率既避开 $X$，又把通向上述完全落入 $X$ 的右侧顶点的边全部指向右侧。这些尝试条件独立，顶点数乘成功概率至少为 $2U$，故全失败概率至多为 $e^{-2U}$。左右互换并对所有输入取并，失败概率至多 $4\cdot2^U e^{-2U}<1$。

选定一次成功实现，每个输入固定一个成功顶点。若两种包含同时成立，两顶点间同一条边必须指向两边，矛盾。

对 $j=0,\ldots,k^5-1$ 使用上面的构造，取 $u=jD$、$v=U-(j+1)D$。将所有适用的 $L(A)$ 与 $R([U]\setminus A)$ 的条目合并为 $T(A)$，大小至多 $2k^5l=10D$。若 $A,B$ 满足引理条件，取 $j=\lceil|A|/D\rceil$，则 $0\le j<k^5$ 且 $(j+1)D\le|B|$。对 $X=A,Y=[U]\setminus B$ 应用刚才的结论，至少一个选中位置落在两集合之外，即落在 $B\setminus A$。证毕。

## 2. 一次选择覆盖所有能量阈值

以下取奇数 $k\ge3$。用 $k$ 进制表示 $[0,N_k)$ 的数，补足前导零，参数为

$$
m=k^{27},\quad n=k,\quad W=mn=k^{28},\quad N_k=k^W.
$$

分成 $m$ 个长度为 $n$ 的块。一个块的能量是其数位平方和，介于 $0$ 和 $k^3$ 之间。对任意能量向量 $E$，展开为

$$
A_E=\{(i,j):1\le i\le m,\ 1\le j\le E_i\}
\subseteq [m]\times[k^3].
$$

右侧恰有 $U$ 个位置。把 $T(A_E)$ 投影到块下标得到 $S(E)$，大小至多 $10D$。若 $E\le F$ 逐坐标成立，又在 $S(E)\cup S(F)$ 上处处相等，则

$$
|\{i:E_i\ne F_i\}|\le |A_F\setminus A_E|<2D.
$$

否则引理给出的差异点投影到某个已选的差异块，矛盾。选取固定顺序并重复填充到 $10D$ 项，空表用第一块填充即可。这正好满足本地 Lean 中的 `Selects` 条件。

## 3. 常数标签与进位

以下独立论证使用至多 $144$ 个标签。每位 $z$ 记录

$$
z\bmod4,\quad \lfloor4z/k\rfloor,\quad
\lfloor\log_2(z+1)\rfloor\bmod3,\quad
\lfloor\log_2(k-z)\rfloor\bmod3.
$$

另记全体数位的平方和。证明若一条非常值四项等差数列只有至多两色，则必为 ABBA，且各数位都是整数等差数列。这里和下文的完整颜色都包含上述信息。

**有三项同色。** 设其位置为 $i<j<l$，三项当前数位为 $x,y,z$。在最低位有 $(l-j)(y-x)\equiv(j-i)(z-y)\pmod k$。因同标签数位相差小于 $k/4$，两边之差的绝对值小于 $3k/4$，所以是等式。原等式减去数位等式再除以 $k$，便可逐位重复。三项数位向量因而严格共线且中项是其余两项的严格凸组合。两端对应不同整数，平方范数的严格凸性与三者能量相等冲突。

**两对同色。** 记四项当前数位为 $a,b,c,d$。由两个中点同余式，

$$
a+c-2b=uk,\qquad b+d-2c=vk,\qquad u,v\in\{-1,0,1\}.
$$

* ABAB 时，两个左端都是偶数，故 $u=v=0$。
* ABBA 时，两左端模 $4$ 相同，因 $k$ 为奇数得到 $u=v$。相加得到 $a+d-b-c=2uk$，绝对值小于 $2k$，故二者为零。
* AABB 时，两左端之和被 $4$ 整除，故 $u=-v$。若非零，可将四个数位同时替换为 $k-1-z$ 使 $u=1$，反射后两端距离标签互换，同色对仍具有相同距离标签。令 $\delta=k+b-c=b+(k-c)>0$。于是 $a=b+\delta,d=c-\delta$。取 $w=\max(b+1,k-c)$，则 $w\le\delta\le2w$。若最大值来自第一项，就比较 $a+1$ 和 $b+1$，否则比较 $k-d$ 和 $k-c$。较大值与较小值之比在 $[2,3]$ 内，二进对数的整数部分相差一或二，模 $3$ 的标签不同，矛盾。

所以每位均有 $u=v=0$。和三项情形一样，可将两个中点等式传给高位。全体数位向量遂为 $v_0+jh$，$h\ne0$。平方范数是二次项系数为 $\|h\|^2>0$ 的二次多项式。两个不同位置等值时，位置之和唯一，故两对只能是 $(0,3),(1,2)$。

## 4. 着色和排除 ABBA

取 $r=2D$。除了第 3 节的标签和总能量，给每个数再记录三项信息。

1. 全部 $m$ 个块的能量向量 $E$。
2. 按 $S(E)$ 的固定顺序存下选中块的完整数位。相同的 $E$ 决定相同的选取和顺序。
3. 一个辅助颜色，用来区分相差至多 $r$ 个块的不同数。把这样的两个数连边，每个数的邻居可用 $r$ 个“块下标、替换块”对描述。列出所有更改，长度不足时重复已有更改。故最大度至多 $(mk^n)^r$，依次贪心着色只需 $(mk^n)^r+1$ 色。

反设存在至多两色的非常值四项等差数列。按第 3 节它是 ABBA，且每个块的四个向量可写成 $v_i+jh_i$，$j=0,1,2,3$。记内侧两项的共同能量向量为 $E$，外侧为 $F$。展开平方得到

$$
2(F_i-E_i)=\|v_i\|^2+\|v_i+3h_i\|^2-
\|v_i+h_i\|^2-\|v_i+2h_i\|^2=4\|h_i\|^2.
$$

所以 $E\le F$，且 $E_i\ne F_i$ 恰好表示内外两对在这个块都发生了变化。内侧同色迫使 $S(E)$ 上所有 $h_i=0$，外侧同色同样迫使 $S(F)$ 上所有 $h_i=0$。第 2 节推出变化块数小于 $2D$。此时内侧两个不同数必须有不同辅助颜色，矛盾。

## 5. 颜色预算和极限

上述构造给出

$$
h(N_k)\le
144^W(1+W(k-1)^2)(k^3+1)^m
(k^k)^{10k^{25}}\big((mk^k)^{2k^{25}}+1\big).
$$

逐项取自然对数，首项为 $O(k^{28})$，其余四项依次为 $O(\log k)$、$O(k^{27}\log k)$、$O(k^{26}\log k)$、$O(k^{26}\log k)$。故 $\log h(N_k)=O(k^{28})$。本地 `BlockSelector.at_scale` 对八标签版本给出显式界 $h(N)\le2^{80k^{28}}$，条件为 $N\le N_k$ 和第 2 节的选择器。

对任意充分大的 $N$，取最小的奇数 $k\ge3$ 满足 $N\le N_k$。于是

$$
(k-2)^{28}\log(k-2)<\log N\le k^{28}\log k.
$$

由单调性 $\log h(N)\le O(k^{28})$，而 $\log N=\Theta(k^{28}\log k)$，$\log\log N=\Theta(\log k)$。因此

$$
0\le\frac{\log h(N)}{\log N}\le\frac{C}{\log\log N}\longrightarrow0.
$$

这证明所求指数为零。结合[循环模板公式](EXPONENT.zh-CN.md)，循环 ABBA 模板的指数下确界也为零。选择位置依赖整个能量向量，且辅助颜色来自贪心分配，因此先前的有界次数多项式障碍不适用于这个构造。
