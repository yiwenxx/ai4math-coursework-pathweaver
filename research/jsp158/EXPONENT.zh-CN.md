# 四项等差数列着色的显式误差、循环模板与多项式障碍

[整数格薄球壳上界及分组阈值](THIN-SHELL.zh-CN.md)已在本地 Lean 中无条件验证，给出 $\log h(N)=O((\log N)^{3/4}(\log\log N)^{1/4})$。另见[分块选择证明](GAMMA.zh-CN.md)和[多尺度取余构造](MULTISCALE.zh-CN.md)。精细增长阶仍有差距。

2026-12-19 · 研究补记，未经同行评审。下文标注定理名的整数不等式由 Lean 4 核验。取实对数、取极限、张量幂推论与整数数位应用为纸笔论证。本文不主张优先权。

区间平移不影响问题，故用 $[0,N)$。ABBA 指两端同色且中间两项同色，允许四项同色。令 $h(N)$ 是使每条非常值四项等差数列至少有三色的最少颜色数。

## 1. 显式上界

[UnconditionalGrowth](../../formal/PathWeaverFormal/UnconditionalGrowth.lean) 中的 `h_pow_le_explicit` 证明，对所有整数 $t\ge1$，

$$
N>2^{58240t^2}\quad\Longrightarrow\quad h(N)^{21t}\le N^{5t+21}.
$$

原有固定基数定理要求 $p>16^{2t}$ 可用且 $N>p^{42t+88}$。取 $M=16^{2t}=2^{8t}$，下节给出的素数满足 $M<p\le M^{56}$ 且 $p\equiv1\bmod30$。因为 $42t+88\le130t$，所以 $p^{42t+88}\le2^{8\cdot56\cdot130t^2}$。这一步保留了原有的着色和颜色预算。

以下 $\log$ 为自然对数。令 $L=\log N$，$B=58240\log 2$。当 $L\ge4B$ 时取 $t=\lceil\sqrt{L/B}\rceil-1$。这一选择在平方根为整数时也满足严格阈值，并有 $t\ge \sqrt{L/B}/2$。于是

$$
\log h(N)\le \frac5{21}L+\frac Lt
\le \frac5{21}L+2\sqrt{BL}.
$$

这给出 $h(N)\le N^{5/21}\exp(O(\sqrt{\log N}))$。常数用于证明增长阶，没有做数值最优化。

## 2. 只需多项式宽度的素数窗口

[QuantitativePrimeProgression](../../formal/PathWeaverFormal/QuantitativePrimeProgression.lean) 中的 `prime_window` 证明，对每个整数 $M\ge64$，区间 $(M,M^{56}]$ 含有模 $30$ 余 $1$ 的素数。证明不使用等差数列素数定理。

设 $n=M^2$，$y_i=30(M^6+i)$，$0\le i<n$。取

$$
F(Y)=\Phi_{15}(1+Y)=1+4Y+14Y^2+28Y^3+39Y^4+36Y^5+21Y^6+7Y^7+Y^8.
$$

由 $Y^8\le F(Y)\le(Y+40)^8$ 和 $M^6\le y_i\le M^7-40$，每个取值在 $[M^{48},M^{56}]$ 中。记 $P=\prod_i F(y_i)$，$H=30^n(n!)^2$，$C=M^{56}$。

固定素数 $\ell$，记 $v=v_\ell$，$K=\max_i v(F(y_i))$。对任意非负整数系数首一多项式 $G$，有

$$
\sum_i\min(K,v(G(y_i)))\le \deg(G)\,[K+v(H)].
$$

证明对次数归纳。常数情形 $G=1$。取使 $v(G(y_j))$ 最大的 $j$，作综合除法 $G(Y)-G(y_j)=(Y-y_j)Q(Y)$。$Q$ 仍首一且系数非负。对 $i\ne j$，$\ell^{v(G(y_i))}$ 整除左边，故该点的截断赋值至多为 $v(|y_i-y_j|)+\min(K,v(Q(y_i)))$。第 $j$ 项至多为 $K$。距离乘积 $30^{n-1}j!(n-1-j)!$ 整除 $H$，归纳即得。截断使后续各层无需再估算商多项式的大小。

若 $P$ 的所有素因子均不超过 $M$，则对每个这样的素数 $\ell$ 有 $\ell^K\le C$。将各素数部分相乘，利用 $H\le M^{5n}$ 得

$$
M^{48n}\le P\le H^8 C^{8M}\le M^{40n+448M}<M^{48n}.
$$

末步用 $M\ge64$。故某个 $F(y_i)$ 有素因子 $p>M$，且 $p\le M^{56}$。[PrimeProgression](../../formal/PathWeaverFormal/PrimeProgression.lean) 的 `cyclotomic_prime` 由 $1+y_i$ 在模 $p$ 下的乘法阶为 $15$ 得出 $p\equiv1\bmod30$。

## 3. 极限存在，且等于循环模板指数的下确界

令 $A(m)$ 为 $\mathbb Z/m\mathbb Z$ 上排除一切非零步长 ABBA 的最少颜色数。即使步长的阶小于四，也要求排除该模式。恒等着色可用，故 $1\le A(m)\le m$。定义

$$
\alpha=\inf_{m\ge2}\frac{\log A(m)}{\log m}.
$$

[MirrorCapacity](../../formal/PathWeaverFormal/MirrorCapacity.lean) 给出下列有限不等式。

* `triple`、`lower`。若长 $n$ 区间有 $r$ 色 ABBA 分离着色 $g$，则 $A(3n)\le3r$。取 $x\mapsto(\lfloor x/n\rfloor\bmod3,g(x\bmod n))$。沿等差数列，商的相邻增量只有 $q=\lfloor s/n\rfloor$ 和 $q+1$。若两对标签都相同，中间增量和三个增量之和均被 $3$ 整除，迫使三次增量相等。余数遂成正向、反向或常值等差数列。前两种违反 $g$ 的性质，常值则 $3n\mid s$。特别地 $A(3n)\le3h(n)$。
* `repeat_cycle`、`upper`。若有 $m$ 周期的 $r$ 色模板，将它用于最低 $k$ 位的每一位。两对颜色相等会先推出 $m\mid s$，再对商重复，故 $m^k\mid s$。只在最终区间上附加一次数位标签与平方能量。由 [DigitPalette.of_mirror_free](../../formal/PathWeaverFormal/DigitPalette.lean)，对奇数 $p$ 及 $N\le\min(m^k,p^D)$ 有
  $$
  h(N)\le 8^D(1+D(p-1)^2)r^k.
  $$
* `rational_upper`、`rational_lower`。若 $r^b\le m^a$，$m^{t^2}\le N\le m^{(t+1)^2}$，取 $k=(t+1)^2$、$D=t+1$、$p=2m^D+1$，得到
  $$
  h(N)^b\le N^a m^{(8b+2a)(t+1)}.
  $$
  若所有模板满足 $m^a\le r^b$，则 $(3N)^a\le(3h(N))^b$。

**纸笔推论。** 下界 $3h(N)\ge A(3N)\ge(3N)^\alpha$ 给出下极限至少为 $\alpha$。固定任一 $m\ge2$ 及 $r=A(m)$，取任意大于 $\log_m r$ 的正有理数 $a/b$。上式中 $t=\lfloor\sqrt{\log_m N}\rfloor$，误差除以 $\log N$ 后趋零。先让 $a/b$ 下降到 $\log_m r$，再对所有 $m$ 取下确界，得

$$
\boxed{\lim_{N\to\infty}\frac{\log h(N)}{\log N}=\alpha.}
$$

这也说明，若 $B(n)$ 只要求在区间内排除 ABBA，则 $A(3n)/3\le B(n)\le h(n)$，三种模型有同一极限指数。若 $\alpha>0$，自动有 $h(N)\ge3^{\alpha-1}N^\alpha$。

### 对两条构造路线的影响

严格突破 $5/21$ 等价于存在一个有限模板满足 $r^{21}<m^5$。有限模板的乘积指数是各因子指数以 $\log m_i$ 为权重的加权平均，因此只重复或混合现有未达标模板无法突破。证明 $\gamma=0$ 则等价于对每个正整数 $b$ 找到一个 $r^b<m$ 的模板。

一种可直接检验的放宽是先允许少量坏数列。若 $\gcd(m,6)=1$，每条非零步长数列的四点互异。若所有坏数列都交于一个大小为 $s$ 的点集，给这些点各自分配一个不同的新颜色即可。任何留下的 ABBA 都必须避开该点集，产生矛盾。因此 $(r+s)^{21}<m^5$ 也足够。这里没有得到达标的具体模板。

## 4. 有界次数分离器的实际颜色数

[PolynomialPaletteBarrier](../../formal/PathWeaverFormal/PolynomialPaletteBarrier.lean) 使用算术表达式的总次数。令 $p$ 为素数，$F:\mathbb F_p^D\to\mathbb F_p^R$ 的坐标次数至多为 $d$。假设对每个非零 $x$，$F(-x)\ne F(x)$ 或 $F(-3x)\ne F(3x)$。仓库的 `SeparatesVec` 取中心为零即蕴含此条件。

**Lean 定理。** 设 $0\le q<p$。若只对 $x\in\{0,\ldots,q\}^D\setminus\{0\}$ 要求上述性质，四个取样点上共用 $C$ 色，则

$$
2dk(p-1)<Dq\quad\Longrightarrow\quad C^2\ge p^k.
$$

`grid_palette` 允许任意颜色类型，只要求任意两色都能用某个拉回后次数至多 $d$ 的标量函数区分。向量情形选取一个不同的坐标即可。`palette_lower_bound` 是 $q=p-1$ 的专门版本，直接接受仓库的分离器接口。

1. 对任意一组异色有序对，可以找到一个低次标量函数，使未区分的对数至多为原数的 $1/p$。选一个区分至少一对的函数 $u$，递归处理 $u$ 未区分的对得到 $w$。在 $w+au$ 中，原来被 $u$ 区分的每一对至多对一个 $a$ 碰撞，其余对的状态不变。平均即可。因而若 $C^2<p^k$，重复 $k$ 次得到在调色板上联合单射的 $k$ 个函数。
2. 记其拉回为 $f_j$。取
   $$
   H(x)=\prod_{j=1}^k\prod_{a\in\{1,3\}}
   \left(1-(f_j(-ax)-f_j(ax))^{p-1}\right).
   $$
   两个尺度按列表计重。费马小定理给出 $H(0)=1$，其余网格点取值为零。总次数至多 $2dk(p-1)$。
3. 沿首坐标取 $q$ 次前向差分，再令首坐标为零。在其余网格上得到原点值为 $(-1)^q$、别处为零的函数。每次非零差分至少降低一次总次数。逐坐标重复得到 $\deg H\ge Dq$，矛盾。直接用全部坐标作测试还得 $Dq\le2dR(p-1)$。

**纸笔消除取整。** 对 $d\ge1$，将同一映射并排作用于 $L$ 个独立块。非零方向至少有一个非零块，联合调色板大小至多 $C^L$，次数仍至多 $d$。当 $Dq>0$ 时取 $k=\lceil LDq/(2d(p-1))\rceil-1$，应用上式并令 $L\to\infty$，得

$$
C\ge p^{Dq/(4d(p-1))}.
$$

特别地全域模型有 $C\ge(p^D)^{1/(4d)}$，与输出中是否存在冗余坐标无关。

### 有平方能量和八标签时的整数数位应用（纸笔）

取奇素数 $p\ge 256$，考虑 $[0,p^{2D})$ 上的着色，颜色由仓库的逐位八标签、数位平方和、模 $p$ 的次数至多 $d$ 的向量多项式组成。令 $c=\lfloor3p/8\rfloor$、$q=\lfloor p/64\rfloor$。对网格方向 $x$，按相邻两位成对取数位

$$
(c+2jx_i,\ c-2jx_i),\qquad j=-3,-1,1,3.
$$

各位都严格在 $(p/4,p/2)$ 内，因为 $3p/8-1-6p/64>p/4$ 且 $3p/8+6p/64<p/2$。在该段 [digitLabel](../../formal/PathWeaverFormal/MirrorDigitTransfer.lean) 的半区固定，$\lfloor(p-1)/(2y)\rfloor=1$，标签只再读取奇偶位，而这里每位都与 $c$ 同奇偶。每对的平方和为 $2c^2+8j^2x_i^2$，故正负尺度相同。非零方向给出四个不同整数，按需要反向排列即为递增等差数列。

把多项式沿 $z\mapsto(c+2z_i,c-2z_i)_i$ 拉回不增加次数。若原着色有效，拉回映射必须在上述网格分离镜像。由于 $q\ge(p-1)/128$，实际颜色数至少为

$$
p^{D/(512d)}=(p^{2D})^{1/(1024d)}.
$$

此结论只覆盖指定的模素数多项式、固定标签和能量模型。它没有处理任意整数值多项式、任意附加标签或无约束着色，单靠这一障碍也无法确定 $\alpha$ 的数值。
