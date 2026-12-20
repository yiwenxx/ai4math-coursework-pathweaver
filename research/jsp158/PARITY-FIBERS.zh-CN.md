# 允许少量进位的循环数位标签下界

2026-12-20 · Erdős 第 160 号问题 · 受限模型 · 待独立审阅

## 1. 问题和结论

把每个坐标暂时看成独立的循环群，是否能用很少的标签迫使同色数位在绝大部分位置满足整数等差关系？以下证明在进制被四整除时，这种标签的成本随维数指数增长。证明借鉴 [Thomas Karam 关于模四的论文](https://arxiv.org/pdf/2612.27199)中的奇偶分组和秩方法。Karam 定理 1.1 给出模四空间中四项等差数列自由集的指数密度上界。本文使用二元矩阵、截断的单项式表和一个可相加的计数不等式，自行推导下述容错版本。

**定理。** 设 $m\ge1$，将 $\{0,\dots,4m-1\}^n$ 涂成 $k$ 色。假设对每条逐坐标模 $4m$ 的四项等差数列 $a,b,c,d$，只要至少有一列的四个数位互异，且 $a,c$ 同色、$b,d$ 同色，就有至多 $n/4096$ 列违反下列两个整数等式中的至少一个，
$$
 a_i+c_i=2b_i,\qquad b_i+d_i=2c_i .
$$
那么
$$
 \boxed{2^n\le k^{121}.}
$$
特别地，直接禁止这样的交替同色也需要这么多颜色。两个整数命题已在 [Carry.lean](../../formal/PathWeaverFormal/ParityFiber/Carry.lean) 中证明，定理为 `carry_barrier` 与 `alternating`，公理检查均只列出 `propext`、`Classical.choice`、`Quot.sound`。

**与区间问题的区别。** 区间中的高位会受到低位进位的影响。模四空间中的数列 $(0,0),(1,1),(2,2),(3,3)$ 逐位成立，换成 $(1,0),(2,1),(3,2),(0,3)$ 后仍逐位模四等差。以第一列为低位时，后一条对应整数 $1,6,11,12$，并不等差。因此本定理不能作为一般 $h(N)$ 的下界。[整数上界构造](BATCHES.zh-CN.md)的换进制只在特定路径上验证中点等式，采用的进制为奇数。

## 2. 交替同色与端点计数

在每个坐标取子群 $\{0,m,2m,3m\}$，用二元向量 $x,u\in\mathbb F_2^n$ 表示点 $m(x+2u)$，这里括号中取普通整数。其颜色写作 $C(x,u)$。下文二元向量的加法都指异或。任取 $x,y,u,v$，记 $h=x+y$，四个点为
$$
 (x,u),\quad(y,v),\quad(x,u+h),\quad(y,v+h). \tag{1}
$$
这是循环数列，因为公差的两倍模 $4m$ 在每列都是 $2mh_i$。若 $x\ne y$，则在 $h_i=1$ 的任一列上四个数位互异。

设 $F(x,u)$ 是数位为 $0$ 或 $3m$ 的坐标个数。用 $|h|$ 表示汉明重量，设 (1) 违反整数等式的坐标数为 $D$。有
$$
 2|h|+F(x,u+h)+F(y,v)\le F(x,u)+F(y,v+h)+4D. \tag{2}
$$
当 $h_i=0$ 时两边端点计数相同。当 $h_i=1$ 而该列满足整数等差时，四个数位恰为子群从小到大或从大到小的排列，两外端点贡献二，两内端点贡献零。若违反整数等差，额外的四已覆盖最大损失。

若两对交替同色，(2) 右边的 $4D$ 可换成 $n/1024$。此处 $x=y$ 时不用假设，因两侧的端点计数完全相同。称得到的不等式为势函数条件。它适用于任意 $0\le F\le n$，并且能逐块相加。若 $C$ 符合条件，则把 $t$ 份颜色列为元组、把 $t$ 份 $F$ 相加，便得到维数 $nt$、颜色数至多 $k^t$ 的同类问题。

把颜色附加编号 $\lfloor2048 F/(n+1)\rfloor$，得到至多 $K=2048k$ 个标签。编号相同的两点，$F$ 之差的绝对值至多为 $n/2048$，这是因为 $F$ 为整数。因此在两对标签相等时
$$
 2|h|\le n/1024+2n/2048,\qquad |h|\le n/968. \tag{3}
$$
这里最后的上界略作放宽，方便下文的整数幂比较。

## 3. 对每个低位选择一个截面

记 $\mathcal B_r=\{b\in\mathbb F_2^n:|b|<r\}$。取
$$
 r=\lfloor54n/121\rfloor+1,\qquad s=\lfloor13n/121\rfloor+1,
 \qquad n<2r+s .
$$
在每个低位 $x$ 上，取标签相同的高位集合 $A_x$，使 $K|A_x|\ge2^n$。不同 $x$ 的标签可以不同。若 $h=x+y$ 同时属于 $A_x+A_x$ 和 $A_y+A_y$，则可在 (1) 取到满足交替同标签的 $u,v$，故 (3) 成立。

假设 $2^n>2K|\mathcal B_r|$。对每个 $x$ 都有 $|A_x|>2|\mathcal B_r|$。令 $m_b(u)=\prod_{i:b_i=1}u_i$。在 $u\in A_x$ 上考虑行向量 $(m_b(u))_{b\in\mathcal B_r}$。取至多 $|\mathcal B_r|$ 个生成行，在余下的元素中再取至多 $|\mathcal B_r|$ 个生成余下行的行。选两次都没有取到的元素 $w$。用两个生成表分别把 $w$ 的行线性表示出来，各加上 $w$ 本身，就得到两组 $S,T\subseteq A_x$，相交仅于 $w$，且
$$
 \sum_{u\in S}m_b(u)=\sum_{v\in T}m_b(v)=0\quad (|b|<r)
$$
在二元域中成立。允许列表计重，除 $w$ 外两表的支撑仍不相交。见 [Pivots](../../formal/PathWeaverFormal/ParityFiber/Pivots.lean)。

## 4. 截面上的低次函数

对固定的 $x$ 取上述两组，构造
$$
 P_x(y)=\sum_{u\in S,v\in T}[y=x+u+v].
$$
此后所有和均在二元域内计算。由交集条件 $P_x(x)=1$。若 $P_x(y)=1$，则 $x+y\in A_x+A_x$。下面证明 $P_x$ 是次数小于 $s$ 的多项式。

写 $a\subseteq b$ 表示支撑的包含。对任意 $z,y$，
$$
 [y=z]=\sum_b m_b(y)[z\subseteq b],
$$
因为等式右边数的是 $z\subseteq b\subseteq y$ 的中间集合，恰在 $z=y$ 时有奇数个。故 $m_b(y)$ 的系数为
$$
 \sum_{u\in S,v\in T}[x+u+v\subseteq b]
 =\sum_{u\in S,v\in T}\prod_{i:b_i=0}(1+x_i+u_i+v_i).
$$
若 $|b|\ge s$，乘积的总次数小于 $2r$，故每一项至少有一侧次数小于 $r$，分别对 $u,v$ 求和后为零。Lean 中以首坐标递推证明同一事实，见 [Masks](../../formal/PathWeaverFormal/ParityFiber/Masks.lean)、[Degree](../../formal/PathWeaverFormal/ParityFiber/Degree.lean)。

## 5. 分离码和秩

取两两距离大于 $n/968$ 的极大低位集合 $X$。按极大性，半径 $\lfloor n/968\rfloor$ 的球覆盖整个低位空间，所以
$$
 2^n\le |X|\,|\mathcal B_{\lfloor n/968\rfloor+1}|.
$$
对 $x,y\in X$，由 (3) 和第 4 节有 $P_x(y)P_y(x)=[x=y]$。记 $P_x(y)=\sum_{a\in\mathcal B_s}c_x(a)m_a(y)$，得到
$$
 [x=y]=\sum_{a,b\in\mathcal B_s}
 \big(c_x(a)m_b(x)\big)\big(m_a(y)c_y(b)\big).
$$
单位矩阵的行秩为 $|X|$，故 $|X|\le|\mathcal B_s|^2$。结合前式，
$$
 2^n\le|\mathcal B_s|^2\,|\mathcal B_{\lfloor n/968\rfloor+1}|. \tag{4}
$$
见 [Section](../../formal/PathWeaverFormal/ParityFiber/Section.lean) 和 [Distance](../../formal/PathWeaverFormal/ParityFiber/Distance.lean)。

## 6. 整数比较和消去常数

对于 $1\le a\le c$，给每个向量分配权重 $a^{|x|}c^{n-|x|}$，权重随重量不增，总和为 $(a+c)^n$。每个重量至多 $an/(a+c)$ 的向量，其权重的 $a+c$ 次方至少为 $(a^ac^c)^n$。于是
$$
 |\mathcal B_{\lfloor an/(a+c)\rfloor+1}|^{a+c}
 (a^ac^c)^n\le ((a+c)^{a+c})^n.
$$
依次用 $(a,c)=(54,67),(13,108),(1,967)$。由以下直接整数比较
$$
\begin{aligned}
 121^{121}&\le 2^{120}54^{54}67^{67},\\
 (121^{121})^{16}&\le 2^{953}(13^{13}108^{108})^{16},\\
 968^{968}&\le 2^{12}967^{967}
\end{aligned}
$$
得到
$$
 |\mathcal B_r|^{121}\le 2^{120n},\qquad
 (|\mathcal B_s|^2)^{968}\le 2^{953n},\qquad
 |\mathcal B_{\lfloor n/968\rfloor+1}|^{968}\le 2^{12n}.
$$
当 $n>0$ 时，(4) 的 $968$ 次方将给出 $968n\le965n$，矛盾。故 $2^n\le2K|\mathcal B_r|$，由第一项估计，
$$
 2^n\le (4096 k)^{121}.
$$
在第 2 节的势函数条件上应用 $t$ 重直积，在直积之后才附加一次编号，得到 $2^{nt}\le4096^{121} k^{121t}$。开 $t$ 次根令 $t$ 趋于无穷即得结论。Lean 的纯整数推导使用 $a>b\ge1$ 时的 $a^{t+1}\ge b^t(b+t)$，故 $a^t\le C b^t$ 不可能对所有 $t$ 成立。维数零时至少有一种颜色，结论也成立。见 [Size](../../formal/PathWeaverFormal/ParityFiber/Size.lean) 和 [Product](../../formal/PathWeaverFormal/ParityFiber/Product.lean)。
