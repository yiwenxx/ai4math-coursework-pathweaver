# 三项等差数列自由集的能量极值与四项着色下界

2026-12-20 · 研究手稿 · 待独立审阅

## 1. 声明和结论

[迭代平滑](ROTH-RESTART.zh-CN.md)及[谱矩倍增](ROTH-POWER.zh-CN.md)复用本文第 2 至 4 节，把下界加强至 $\log h(N)\ge(\log N)^{1/5}\exp(c\sqrt{\log\log N})$。

本文给出一般定量 Roth 问题的一个上界，并用它估计四项着色问题。整数形式的主定理已在本地 Lean 4 内核中无条件验证，见第 8.1 节。手稿、与原题的对应和文献归属仍待独立审阅。

**定理。** 存在绝对常数 $c>0$，对充分大的 $M$，若 $E\subseteq\{0,\ldots,M-1\}$ 不含正公差三项等差数列，则

$$
|E|\le M\,2^{-c(\log M)^{2/11}}. \tag{1}
$$

因此 $h(N)\ge 2^{c'(\log N)^{2/11}}$。确切地说，令 $M=\lceil2N/3\rceil$，$r_3(M)$ 为这样的 $E$ 的最大大小。前三分之二段中若有三项等差数列 $x,y,z$，则 $3z<2N$，下一项 $(3z-x)/2<N$。三项同色会使扩展后的数列至多两色，所以每个色类在该段中都合格。已形式化的桥梁是 [FractionalConflict.lower](../../formal/PathWeaverFormal/FractionalConflict.lean) 的 $M\le h(N)r_3(M)$。

### 来源与边界

* [Raghavan，Improved Bounds for 3-Progressions，第 1.4 定理和第 4 节](https://arxiv.org/pdf/2603.27045) 提供了可用于本题的 $1/6$ 次幂带对数损失下界，也提供了下文自相关矩、加权筛选和局部傅里叶分析的出发点。
* [Kıral 的摘要](https://aixiv.online/abs/2611.03316)提出按谱质量区分不同增密步骤，目标是去掉 $1/6$ 次幂估计的重对数损失。此次未取得其 PDF，下面单独证明所用的谱估计。
* [555tery 的公开研究记录第 33 条](https://github.com/555tery/quandle-orbit-series/issues/135) 列出了 $2/11$ 候选指数、多层筛选与经验抽样的思路和各阶段的数量级，也强调了完整证明有待审查。本文没有使用未公开的证明包。这里以一列按允许集合大小定义的自相关能量极值来控制每次扩大，并给出全部推导。本文不主张首创性。

下文不用任何未经证明的密度增量定理。实数对数以 $2$ 为底，$\ln$ 表示自然对数，隐含常数均为绝对常数。

## 2. 约定和两个初等工具

在奇阶循环群 $G=\mathbb Z/n\mathbb Z$ 上工作。全群取均匀概率，$\beta_S=|S|/n$，$\mu_S=1_S/\beta_S$ 表示非空集合的概率密度。卷积、自相关和傅里叶系数取为

$$
(f*g)(t)=\mathbb E_x f(x)g(t-x),\qquad
(f\circ f)(t)=\mathbb E_x f(x)f(x-t),\qquad
\widehat f(\gamma)=\mathbb E_x f(x)e^{-2\pi i\gamma x/n}.
$$

函数均为实值。对频率求和不归一化。有限几何级数给出字符正交性，故可用傅里叶反演和 Parseval 等式。卷积变为逐点乘积，自相关变为模平方，逐点乘积变为频率上的求和卷积。

### 2.1 Bohr 集与单侧正则性

记 $\chi_k(x)=e^{2\pi ikx/n}$，$g_k(x)=|\chi_k(x)-1|$。给定长度为 $d$ 的频率表 $\Gamma$，令

$$
 B(\Gamma,\rho)=\{x:g_k(x)\le\rho\ (k\in\Gamma)\}.
$$

允许重复频率，$d$ 称为秩。由单位复数的乘法，$g_k(x\pm y)\le g_k(x)+g_k(y)$，$g_k(x-y)=|\chi_k(x)-\chi_k(y)|$。

在 $B(\Gamma,2\rho)$ 中，$\chi_k(x)-1$ 的实部和虚部都落在 $[-2\rho,2\rho]$。对每个频率的两个分量各二分三次，每次保留较多元素的一半，留下至少 $64^{-d}$ 比例的点。剩下任意两点的字符之差在两个分量上都至多 $\rho/2$，取与某个基点的差即落在 $B(\Gamma,\rho)$。由此

$$
 |B(\Gamma,2\rho)|\le 2^{6d}|B(\Gamma,\rho)|,\qquad
 n\le 2^{6jd}|B(\Gamma,\rho)|\quad(2^j\rho\ge2).
$$

取整数 $b\ge8$，$q=2^{8b}$，$s=256b+1$，$J=2^{256b}=q^{32}$，$\eta=2^{-10}$，$\xi=2^{-16}$。半径尺度 $e$ 是非负整数。记 $\Delta_e=2^{-(e+s)}$。在尺度 $e$ 选一个半径 $2^{-e-1}\le\rho\le 2^{-e}$，同时记

$$
 B=B(\Gamma,\rho),\qquad B^{1/2}=B(\Gamma,\rho+\Delta_e/2),\qquad
 B^+=B(\Gamma,\rho+\Delta_e).
$$

这里上标 $1/2$ 表示使用一半的扩张量。所需的正则性只有 $|B^+|\le(1+\xi)|B|$。

只要 $65536(6d+1)\le J$，这样的半径总存在。依次考察半径 $2^{-e-1}+i\Delta_e$，$0\le i\le J$。若每一步体积增长因子都大于 $1+\xi$，由 $(1+\xi)^{65536}\ge2$，首尾比将超过 $2^{6d}$。这与倍增界矛盾。见 [Ball.lean](../../formal/PathWeaverFormal/Roth/Ball.lean) 和 [Regular.lean](../../formal/PathWeaverFormal/Roth/Regular.lean)。

### 2.2 局部大谱的同时近似

设 $W$ 为尺度 $e$、秩 $d$ 的正则集，$S\subseteq W^{1/2}$，$|S|\ge 2^{-H}|W|$，$H\ge0$。给定正整数 $D$，设

$$
 \Delta_\theta(S)=\{k:|\widehat{\mu_S}(k)|\ge\theta\},\qquad
 m=8D^2(H+3).
$$

若 $m\le J$ 且所用秩都满足 2.1 的条件，则在任一指定尺度 $e'\ge e+4s$ 存在秩至多 $d+m$ 的正则 $B^*$，使

$$
 g_k(t)\le\eta\quad (t\in B^*,\ k\in\Delta_{1/D}(S)). \tag{2}
$$

**证明。** 在尺度 $e+2s$、同一频率表上取正则集 $V$。记 $\Lambda=\Delta_{1/2}(V)$。在 $\Delta_{1/D}(S)$ 内贪心选一个极大子集 $\Omega$，使其非平凡的系数属于 $\{-1,0,1\}$ 的线性组合都在 $\Lambda$ 外。

若能取出 $m$ 个这样的频率，对每个 $\omega\in\Omega$ 令 $c_\omega=\mathbb E_{x\in S}\chi_\omega(x)$，$v_\omega(x)=\operatorname{Re}(\overline{c_\omega}\chi_\omega(x))/4$。令 $P=\prod_\omega(1+v_\omega)$，只取这 $m$ 项。固定一项，写 $v=v_\omega$、$a=|c_\omega|^2$。则 $1/D^2\le a\le1$，$\mathbb E_S v=a/4$，$v^2\le a/16$。逐点有

$$
 (1+v)(1-v)\ge1-a/16\ge(1+1/(8D^2))(1-a/4).
$$

先对 $x\in S$ 取几何平均，再用 $1-v$ 的几何平均不超过 $1-a/4$，得到 $1+v$ 的几何平均至少为 $1+1/(8D^2)$。对全部频率相乘，再用一次算术平均与几何平均不等式，得到

$$
 \mathbb E_S P\ge (1+1/(8D^2))^m\ge2^{H+3}.
$$

另一方面，取 $W^+$ 上的均匀分布，加上 $m$ 个独立的 $V$ 上均匀变量，记所得分布为 $\pi$。对每个 $x\in S$ 和每种 $m$ 步之和 $t$，都有 $x-t\in W^+$，因为 $m2^{-(e+2s)}\le\Delta_e/2$。故 $\pi(x)=1/|W^+|$。$P$ 的展开常数项为一，其他项的频率在 $\Lambda$ 外，在 $\pi$ 下各自的字符期望模至多 $2^{-m}$。系数绝对值之和至多 $(1+1/4)^m$，因此 $\mathbb E_\pi P\le 2$。用 $P\ge0$ 得 $\mathbb E_S P\le 2|W^+|/|S|\le 2^{H+2}$，矛盾。

故 $|\Omega|<m$。由极大性和 $\Lambda$ 的对称性，目标频率都能写成 $\Lambda$ 的一个元素加上至多 $m$ 个 $\Omega$ 中频率的带符号和。将 $\Omega$ 追加到原频率表，在尺度 $e'$ 取正则集 $B^*$。任取 $t\in B^*$，则 $V,V+t\subseteq V^+$。对 $k\in\Lambda$，比较两次字符求和得到

$$
 \tfrac12 g_k(t)\le|\widehat{\mu_V}(k)|g_k(t)
 \le |V\mathbin{\triangle}(V+t)|/|V|\le2\xi .
$$

其余频率之和造成的变化至多 $m2^{-e'}\le\eta/2$。三角不等式给出 (2)。这部分的 Lean 证明见 [Riesz](../../formal/PathWeaverFormal/Roth/Riesz.lean)、[Walk](../../formal/PathWeaverFormal/Roth/Walk.lean)、[Chang](../../formal/PathWeaverFormal/Roth/Chang.lean) 和 [Extension](../../formal/PathWeaverFormal/Roth/Extension.lean)。

## 3. 从缺少三项等差数列得到高矩

取 $n=3^{k+1}$ 为严格大于 $2M$ 的最小三的幂，$2M<n\le6M$。原集合 $E$ 在此群中没有非平凡三项等差数列，因为两端之和与两倍中项相差的绝对值小于模数。假设 $E$ 非空，记 $\alpha_0=|E|/n$。取最小的整数 $b\ge8$，使得

$$
 q=2^{8b},\qquad 12M\le 2^{q^2}|E|.
$$

则 $\alpha_0\ge 2\cdot2^{-q^2}$。以下每一步都使用同一个 $q$。在正则 $B=B(\Gamma,\rho)$ 内有一个不含非平凡三项等差数列的集合 $A$，相对密度为 $\alpha\ge\alpha_0$。最初可取 $\Gamma=\{0\}$，尺度 $e=0$，$A=E$。若当前尺度为 $e$，取正则 $B_1',B_2'$ 的尺度分别为 $e+2s,e+4s$，频率表不变。

若 $|B_1'|<2^{2q^2+4}$，停止迭代。若某个 $B_i'$ 的平移内 $A$ 的相对密度至少 $(1+\xi)\alpha$，直接增密。其余情形可取 $t\in B^+$，使 $A-t$ 在两个 $B_i'$ 内的相对密度都至少 $(1-\eta)\alpha$。事实上，$t$ 在 $B^+$ 中平均时，两个相对密度的期望均恰为 $|A|/|B^+|\ge\alpha/(1+\xi)$，因为 $A-B_i'\subseteq B^+$。取两项之和不小于平均值的 $t$，减去任一项的上限 $(1+\xi)\alpha$ 即得下界。见 [Roth.common](../../formal/PathWeaverFormal/Roth/Density.lean)。

令 $B'=B_1'$，$A'=(A-t)\cap B'$，$\beta=|B'|/|G|$，$\alpha'=|A'|/|B'|$，则 $\alpha'\ge2^{-q^2}$。记 $D=2\cdot B_2'$ 为群内逐点倍乘，$C=2\cdot((A-t)\cap B_2')$。群阶为奇数，倍乘为自同构，因此 $D$ 为正则 Bohr 集，秩和半径与 $B_2'$ 相同，$|C|/|D|\ge2^{-q^2}$。取正则 $W$，尺度 $e_W=e+6s$，使用 $D$ 的频率表，即将 $\Gamma$ 逐项乘以 $2^{-1}\bmod n$。于是对 $i\in W$ 和 $k\in\Gamma$，$g_k(i/2)\le2^{-e_W}$ 且 $g_k(i)\le2^{1-e_W}$。这说明了后面同时使用两个频率表时的包含关系，没有增加秩。

定义非负函数与能量

$$
 F=\beta(\mu_{A'}\circ\mu_{A'}),\qquad
 \mathcal E(X)=\mathbb E_{x,x'\in X} F(x-x')
 =\beta\sum_\gamma |\widehat{\mu_{A'}}(\gamma)|^2 |\widehat{\mu_X}(\gamma)|^2.
$$

显然 $F\le1/\alpha'\le2^{q^2}$。记 $\nu=\mu_W\circ\mu_W$。我们证明对 $p=16q^2$，

$$
\|F\|_{L^p(\nu)}\ge 5/4. \tag{3}
$$

取 $B_0=(B')^+$，$f=\mu_{A'}-\mu_{B_0}$，$g=\beta(f\circ f)$。对 $z\in D$，$z-A'\subseteq B_0$。对 $z\in W-W$ 也有 $A'\pm z\subseteq B_0$。在这两个范围内，$B_0$ 和 $z+B_0$ 都包含 $B'$，因为原频率的弦长至多分别为 $2\cdot 2^{-e-4s}$ 和 $4\cdot 2^{-e-6s}$，都小于 $\Delta_{e+2s}$。写 $u=|B'|/|B_0|\ge15/16$，则

$$
 15/16\le u\le 2u-\beta(\mu_{B_0}*\mu_{B_0})(z)\le 2u-u^2\le1.
$$

这里用了 $B_0=-B_0$ 和交集的上下界。在 $C$ 上，$\beta(\mu_{A'}*\mu_{A'})(z)=1/((\alpha')^2|B'|)\le1/16$，因为唯一的有序表示是两个中项相加，且停止条件没有触发。展开得在 $C$ 上有 $\beta(f*f)(z)\le-7/8$。在 $\nu$ 的支持上展开自相关，得 $|F-(1+g)|\le1/8$。

下面给出一个直接的内积证明。令 $s=\beta(f*f)$。固定 $t\in G$，对 $x,y\in W$ 引入实向量

$$
 L_x=\left(1,\left(\sqrt{\beta/|G|}\, f(i+x)\right)_{i\in G}\right),
 \qquad R_y=\left(1,\left(-\sqrt{\beta/|G|}\,f(t-y-i)\right)_{i\in G}\right).
$$

逐项相乘再平移或反射求和变量，得到

$$
 \langle L_x,L_y\rangle=\langle R_x,R_y\rangle=1+g(x-y),
 \qquad \langle L_x,R_y\rangle=1-s(t+x-y).
$$

取 $p$ 次张量幂再对 $W$ 求平均。两个平均向量的平方范数相等，它们的内积至多为这个共同的值。等价地说，把两个平均向量相减，其平方范数非负。因此

$$
 \mathbb E_{x,y\in W}(1-s(t+x-y))^p\le
 \mathbb E_{x,y\in W}(1+g(x-y))^p.
$$

令 $U=2\cdot (B_2')^+$，则 $C-(W-W)\subseteq U$ 且 $|U|\le 2^{q^2+1}|C|$。对上式在 $t\in U$ 平均。由于 $p$ 为偶数，左侧对每个 $x,y$ 都可以仅保留 $t+x-y\in C$ 的贡献，得到

$$
 2^{-q^2-1}(15/8)^p
 \le \mathbb E_\nu(1+g)^p
 \le (9/8)^p\big((5/4)^p+\mathbb E_\nu F^p\big).
$$

右侧用了 $|1+g|\le F+1/8\le(9/8)\max(5/4,F)$。又 $(4/3)^3\ge2$ 且 $3(q^2+2)\le p$，故 $(15/8)^p\ge2^{q^2+2}(9/8)^p(5/4)^p$。整理即得 (3)。

[Gram.moment](../../formal/PathWeaverFormal/Roth/Gram.lean) 用坐标归纳证明了上述张量幂比较。[High.local_moment](../../formal/PathWeaverFormal/Roth/HighMoment.lean) 用 $s\le-7/8$、$|1+g|\le F+1/8$ 和包含及大小关系推出 (3)。Lean 中卷积是普通求和，集合概率在每个元素上取 $1/|A|$，相应地缩放因子是 $|B'|$。这与本文的归一化约定给出相同的 $F,g,s$。

## 4. 筛选的两种输出

给定非空集合 $X,Y$ 和正整数 $v$，写

$$
 \tau=(\mathbb E_{x\in X,y\in Y} F(x-y)^v)^{1/v}.
$$

若 $\tau\ge1$，可取 $X'\subseteq X$、$Y'\subseteq Y$，各保留至少 $(\alpha')^v/4$ 的比例，且达到以下任一种指定目标。两个目标允许用不同的子集。

* **均值目标**为 $\mathbb E_{X',Y'}F(x-y)\ge 2^{-1/v}\tau$。由傅里叶展开和柯西不等式，这给出 $\sqrt{\mathcal E(X')\mathcal E(Y')}\ge2^{-1/v}\tau$。
* **频率目标**为 $\Pr_{X',Y'}[F(x-y)<2^{-32/v}\tau]\le2^{-31}$。

证明时将 $v$ 个独立均匀的 $G$ 元素 $s_j$ 作为平移，同时保留满足 $x+s_j\in A'$ 对所有 $j$ 都成立的 $x$，对 $y$ 同样处理。固定 $x,y$ 同时保留的概率为 $((\alpha')^2\beta F(x-y))^v$。记两个保留比例为 $a_s,b_s$，则

$$
\mathbb E_s a_s b_s=((\alpha')^2\beta\tau)^v,\qquad
\mathbb E_s a_s=\mathbb E_s b_s=(\alpha'\beta)^v.
$$

按 $a_s b_s$ 加权抽 $s$ 后，从保留的两个集合独立均匀抽 $x,y$。两个比例中任一小于 $(\alpha')^v/4$ 的总概率至多 $1/2$。此联合分布在 $x,y$ 上的边缘分布恰为原均匀分布乘 $F(x-y)^v/\tau^v$，故低于 $2^{-32/v}\tau$ 的概率至多 $2^{-32}$。条件化于两个集合都足够大即得频率目标。均值目标则用同一边缘分布下 $\mathbb E F(x-y)^{-v}\le\tau^{-v}$，零值对没有质量。条件化后上界乘二，再对凸函数 $t\mapsto t^{-v}$ 用 Jensen 不等式并选取一个 $s$ 即得。均值目标中没有每次都要付出的固定比例损失。

### 4.1 整数化及 Lean 验证

以 $a=|A'|,b=|B'|$ 计，令 $f(x,y)$ 是单个平移同时保留这一对的平移数，则 $F(x-y)=bf(x,y)/a^2$。令 $n=|X||Y|$，$T=\sum_{x,y}f(x,y)^v$，$\tau\ge1$ 等价于 $n a^{2v}\le b^vT$。每个点恰有 $a$ 个平移可选，每对点共同通过 $v$ 次检查的元组数恰为 $f^v$。对任一侧太小的元组弃用之后，每对点留下的元组数记为 $g(x,y)$，有 $0\le g\le f^v$、$G=\sum g\ge T/2$。这一步见 [Sift.kept_pairs](../../formal/PathWeaverFormal/SiftRectangles.lean)。

写 $A=\sum fg$。有 $G^{v+1}\le n A^v$。一种纯整数证明是先由 $(v+1)xy^v\le x^{v+1}+v y^{v+1}$ 推出当 $z\le y^v$ 时 $(v+1)xz\le x^{v+1}+vyz$，再取 $x=A,y=Gf,z=G^v g$ 求和消项，零值情形单独处理。对应 [PowerMean.tilt](../../formal/PathWeaverFormal/PowerMean.lean)。因此保留元组中存在一对集合的 $f$ 均值至少 $A/G\ge(T/(2n))^{1/v}$。另一方面，在 $n2^{32}f^v\le T$ 的点对上，$g$ 的总和至多 $2^{-32}T$，按元组取平均即得频率目标。这两种输出分别在 [Sift.high_mean 和 Sift.frequent](../../formal/PathWeaverFormal/Sifting.lean) 中证明，实际形式适用于任意单点通过次数恒定的有限检查表。

## 5. 能量极值及尺度的选择

下面用同一环境内不同大小集合的最大能量做比较。先选好环境，给后面按平移抽样留出边缘空间。

设 $D_0=1024q^3$，$K=65536$，$U=KD_0$，$I=10q$。将 $W$ 的频率表和半径记作 $\Gamma_W,\rho_W$。取

$$
 W(z)=B(\Gamma_W,\rho_W+z\,2^{-e_W-2s}),\quad z=0,\ldots,q^6 .
$$

因 $q^6\le J$，这些集合都包含于 $W^{1/2}$。对 $0\le i\le I$ 定义

$$
 b_i(z)=\max\left(0,\ \log\max_{\substack{X\subseteq W(z)\\ |X|\ge 2^{-iD_0}|W|}}\mathcal E(X)\right),
 \qquad z_i(z)=\lfloor64q\,b_i(z)\rfloor.
$$

这里也可直接定义 $z_i$ 为 $0$ 和所有满足 $2^j\le\mathcal E(X)^{64q}$ 的非负整数 $j$ 中的最大值。只对正记录要求有实现者。$0\le z_i(z)\le64q^3$，且对 $i,z$ 都单调不减。对 $i$ 求和再对 $z$ 望远镜求和，因 $(I+1)64q^3<q^6$，可取一个 $z<q^6$ 使得同时有

$$
 z_i(z+1)=z_i(z),\qquad b_i(z+1)-b_i(z)<1/(64q)\quad(0\le i\le I). \tag{4}
$$

记 $R=W(z), R^+=W(z+1), b_i=b_i(z)$。在尺度 $e_W+3s$ 取同一频率表的正则 $T$，则 $R+T-T\subseteq R^+$。$R,R^+$ 的大小都不超过 $2|W|$。

对 $X=Y=W$ 用 (3) 和第 4 节的均值目标，取 $v=16q^2$。两集合各自的对数损失至多 $v q^2+2\le q D_0$。其中至少一个集合的能量不小于 $2^{-1/v}\cdot5/4$，故 $b_q\ge1/4$。

### 5.1 数列引理

记 $d_{i+1}=b_{i+1}-b_i$。以下两项至少一项成立。

1. 某个 $i\le I$ 有 $b_i\ge bq$。
2. 某个 $i<I$ 有 $b_i\ge1/8$。令 $h_i=1$（若 $b_i<q$）或 $h_i=b$（若 $b_i\ge q$）。则 $d_{i+1}\le h_i$，且对每个 $j\ge1$ 使 $s=i+1-Kj\ge0$ 的情形，有
   $$
   b_i-b_s\ge d_{i+1}+(2j+100)/q . \tag{5}
   $$

**证明。** 取最早的 $i_0\le q$ 满足 $b_{i_0}\ge 1/8+i_0/(64q)$。此时任意 $s<i_0$ 都有 $b_{i_0}-b_s\ge(i_0-s)/(64q)$。若两种结果暂时都没有出现，则从 $i=i_0$ 起，每一步要么 $d_{i+1}>h_i$，要么某个 (5) 失效。归纳可得

$$
 d_{i+1}\ge 1/(64q),\qquad
 d_{i+1}\ge \min\{h_i,\ d_i+d_{i-1}+1/q\}. \tag{6}
$$

第二式只计算从 $i_0$ 开始已经走过的最后至多两步，缺项记为零。事实上，若 (5) 失效，在 $b_i-b_s$ 中留下最近的至多两步，其余的差至少为 $(Kj-3)/(64q)$，它严格大于 $(2j+101)/q$。这也维持了对每个先前 $s$ 的斜率下界。

在阈值固定为 $H$ 的连续一段，(6) 保证从第一步起，每两步可将下界翻倍，直至 $H$。具体地，该段第 $2u+1,2u+2$ 步的增量至少为 $\min(H,2^u/q)$。由于 $2(1+\lceil\log(qb)\rceil)<q$，连续 $2q$ 步足以把 $b_i$ 从非负值推至 $q$，再有 $2q$ 步就足以到 $bq$。$i_0\le q$，这与两项到 $I=10q$ 都未出现矛盾。

[RothEnvelope.at_parameter](../../formal/PathWeaverFormal/RothEnvelope.lean) 验证了这一步的整数版本。取 $\widetilde z_i=64q+z_i=\lfloor64q(b_i+1)\rfloor$，使用 $\widetilde z_q\ge80q$。在稳定情形，程序给出 $z_{i+1}<z_i+64q h_i$ 以及 $2z_i\ge z_{i+1}+z_s+64(2j+102)$。还原为实数时前式保证 $d_{i+1}<h_i$，后式保留的两个单位足以吸收舍入误差。若第一阶段在 $b_i\ge q$ 时就给出了 $h_i=1$ 的证书，放宽到 $b$ 仍成立。

### 5.2 用 (5) 排除大的水平集

先处理第 2 种结果。取实现 $b_i$ 的集合 $C_0$，记 $M_*=2^{b_i}$。对 $C_0,C_0$ 用第 4 节的频率目标，取 $v=q$。因为 $L^q$ 范数不小于均值 $M_*$，可得 $X,Y\subseteq R$，满足

$$
 \min(|X|,|Y|)\ge2^{-iD_0-q^3-2}|W|,\qquad
 \Pr_{X,Y}(x-y\in S)\ge1-2^{-31},
\qquad S=\{t:F(t)\ge 2^{-32/q}M_*\}. \tag{7}
$$

两集合能量均不超过 $2^{b_{i+1}}\le 2^{h_i}M_*$。置

$$
 P(x)=\Pr_{y\in Y}(x-y\in S),\qquad
 H_j=\{x\in R^+:P(x)\ge 2^{-j}\}\quad(j\ge1).
$$

关键估计是

$$
 |H_j|\le 2^{jU}|X|\qquad (j\ge1). \tag{8}
$$

若 $s=i+1-Kj<0$，则 (7) 给出的右侧已超过 $2|W|$。其余情形有 $j\le10q/K$。反设 (8) 不成立，则

$$
 \left(\mathbb E_{x\in H_j,y\in Y} F(x-y)^q\right)^{1/q}
 \ge 2^{-(j+32)/q}M_*\ge1 ,
$$

末式用 $b_i\ge1/8$。对 $H_j,Y$ 用第 4 节的均值目标，指数仍为 $q$，得到 $X',Y'$，其中

$$
 |X'|\ge2^{-sD_0}|W|,\quad |Y'|\ge2^{-(i+1)D_0}|W|,\quad
 \sqrt{\mathcal E(X')\mathcal E(Y')}\ge 2^{-(j+33)/q}M_* .
$$

前两式用 $2(q^3+2)\le D_0$。注意 $X'\subseteq R^+$，$Y'\subseteq R$。由 (4) 及极值的定义，

$$
 2b_i-2(j+33)/q\le b_s+1/q+b_{i+1},
$$

与 (5) 矛盾。于是 (8) 对每个 $j$ 同时成立。这里允许的扩大倍数随 $j$ 成指数增长，这使低成功率处的损失由同一列极值控制。

### 5.3 第 1 种结果

若有 $b_i\ge bq$，在 $R$ 内另取依次放松大小条件的极值，大小下限为 $2^{-iD_0-4q^2 l}|W|$，$l=0,\ldots,q^2$。这列对数极值起点为正，终点至多 $q^2$，故有相邻两项的差至多一。取前一项的最优集合 $C_0$，能量记为 $M_*\ge2^{bq}$。用第 4 节的频率目标，取 $v=1$。得到 $X,Y\subseteq R$，能量各至多 $2M_*$，且相对于 $W$ 的对数大小损失不超过 $2^{14}q^4$。仍有 (7) 的概率结论，此时 $S=\{t:F(t)\ge2^{-32}M_*\}$。取 $U=2^{15}q^4$，(8) 由 $|R^+|\le2|W|$ 直接成立。

## 6. 从水平集估计取得许多平移

统一记第 5 节两种结果中的 $S=\{t:F(t)\ge a M_*\}$，$a=2^{-32/q}$ 或 $2^{-32}$。每种情形都有 $|X|,|Y|\ge2^{-2^{14}q^4}|W|$，且 (7) 的概率结论和相应的 (8) 成立。

取 $m=2^{24}U$，从 $Y$ 独立均匀抽取有序样本 $\mathbf y=(y_1,\ldots,y_m)$，允许重复。定义

$$
 W(\mathbf y)=\{x\in G:\#\{l:x-y_l\in S\}\ge(1-\eta/4)m\}.
$$

这个集合在整个群中定义，故将样本同时平移时它也作同样平移。称样本合格，若

$$
 |X\setminus W(\mathbf y)|\le\eta |X|,
 \qquad
 \#\{x\in W(\mathbf y)\cap R^+: P(x)\le1-\eta\}\le\eta |X|. \tag{9}
$$

至少一半样本合格。第一项的期望至多 $4\cdot 2^{-31}|X|/\eta$，这是先平均失败次数再用 Markov 不等式。为估计第二项，忽略 $P(x)=0$ 的点，其余按 $2^{-j}\le P(x)<2^{1-j}$ 分层。若 $P(x)\le1-\eta$，则对第 $j$ 层，

$$
 \Pr[x\in W(\mathbf y)]\le 2^{-2^{-16}jm}.
$$

对 $j=1,2$，设失败次数为 $Z$。由 $\mathbb E 2^{-Z}\le(1-\eta/2)^m$，所求概率至多 $2^{\eta m/4}(1-\eta/2)^m$，满足上式。对 $j\ge3$，枚举成功位置给出的上界为 $2^m 2^{-(j-1)(1-\eta/4)m}$，同样足够。因此由 (8)，第二项的期望至多 $|X|\sum_{j\ge1}2^{jU-2^{-16}jm}<\eta |X|/4$。两次应用 Markov 不等式便得到合格样本所占的比例。

将每个合格样本按每个 $t\in T$ 逐项同时加 $t$，所得元组均在 $(Y+T)^m$ 中。由计数，存在一个固定的元组 $\mathbf w$ 和一个非空集合 $Z\subseteq T$，使得每个 $z\in Z$ 都有 $\mathbf w-z$ 合格，且

$$
 \frac{|Z|}{|T|}\ge \frac12\left(\frac{|Y|}{|Y+T|}\right)^m
 \ge 2^{-O(Uq^4)}. \tag{10}
$$

最后一步使用 $Y+T\subseteq R^+$ 和 $|Y|\ge 2^{-2^{14}q^4}|W|$。选定 $z_0\in Z$。对每个 $z\in Z$，由 (9) 的第一项，至少 $1-\eta$ 比例的 $x\in X$ 满足 $x+z-z_0\in W(\mathbf w-z_0)$。这些平移点都在 $R+T-T\subseteq R^+$。对固定样本 $\mathbf w-z_0$ 用 (9) 的第二项，再利用平移单射，得至少 $1-2\eta$ 比例的 $x\in X$ 满足 $P(x+z-z_0)>1-\eta$。因此

$$
 \mathbb E_{z\in Z,x\in X,y\in Y} F(x-y+z-z_0)
 \ge (1-3\eta)a M_* . \tag{11}
$$

这里先选出一个公共元组，再使用合格样本的确定性性质。[Empirical.rare](../../formal/PathWeaverFormal/EmpiricalTails.lean) 给出每层足够用的整数尾界 $2^{-j(U+14)}$。[Empirical.many](../../formal/PathWeaverFormal/EmpiricalTables.lean) 对包括成功率为零的全部点计数，证明至少一半样本合格。[Empirical.translations](../../formal/PathWeaverFormal/EmpiricalTranslations.lean) 以 (7) 的概率结论、(8)、包含关系和平移的单射性与相容性为前提，给出 (10) 的第一个不等式和对每个 $z\in Z$ 都成立的失败比例上界 $3/1024$。对 $F$ 用非负性即得 (11)。

## 7. 谱质量与增密

记 $w_\gamma=\beta|\widehat{\mu_{A'}}(\gamma)|^2$，并用 $w(\Delta)$ 表示频率集合上的权重和。设 $\mathcal E(X),\mathcal E(Y)\le 2^h M_*$。在 5.2 的情形取 $h=h_i$，在 5.3 的情形取 $h=1$。柯西不等式给出

$$
 \sum_{\gamma}w_\gamma |\widehat{\mu_X}(\gamma)\widehat{\mu_Y}(\gamma)|
 \le 2^h M_* .
$$

在 (11) 的傅里叶展开中，取 $\theta=2^{-42-h}\le\eta a 2^{-h}$，$\Delta=\Delta_\theta(Z)$。$\Delta$ 外的频率贡献绝对值之和不超过 $\eta a M_*$，因此

$$
 \sum_{\gamma\in\Delta} w_\gamma |\widehat{\mu_X}(\gamma)\widehat{\mu_Y}(\gamma)|
 \ge (1-4\eta)a M_* . \tag{12}
$$

特别是 $w(\Delta)\ge(1-4\eta)aM_*$。对 $Z\subseteq T$ 用 2.2，(10) 给出可新增的秩为 $O(Uq^4\theta^{-2})$。

一般地，只要 (2) 在频率集 $\Lambda$ 上成立，就有

$$
 \beta\|\mu_{A'}*\mu_{B^*}\|_\infty
 \ge \beta\|\mu_{A'}*\mu_{B^*}\|_2^2
 \ge (1-\eta)^2 w(\Lambda). \tag{13}
$$

第一步用卷积非负且均值为一，第二步用 Parseval 和 $|\widehat{\mu_{B^*}}|\ge1-\eta$。将左端乘以 $\alpha'$ 就是 $A'$ 在某个 $B^*$ 的平移内的最大相对密度。因此回到 $A$，可取得增密因子至少 $(1-\eta)^3 w(\Lambda)$。

在 5.2 且 $b_i<q$ 时多作一次区分。若 $w(\Delta)\ge qM_*$，就直接用 $Z$。否则在 (12) 中只保留 $|\widehat{\mu_X}(\gamma)|\ge2^{-42}/q$ 的项，被删部分总贡献小于 $\eta a M_*$。这时 $w(\Delta_{2^{-42}/q}(X))\ge (1-5\eta)a M_*$。对 $X\subseteq W^{1/2}$ 用 2.2，只需新增 $O(q^6)$ 个频率。无需把 $X$ 和 $Z$ 的两个大谱同时加入。

综上，每一次未停止的步骤都能实现下表中的一行。对数增益是相对原 $\alpha$ 的密度倍数的二进对数。第一行还包括第 3 节一开始的直接增密。

| 情形 | 新增秩上界 | 对数增益下界 |
|---|---:|---:|
| 5.2，$b_i<q$，小谱质量 | $O(q^6)$ | $\Omega(1)$ |
| 5.2，$b_i<q$，大谱质量 | $O(q^7)$ | $\Omega(\log q)$ |
| 5.2，$b_i\ge q$ | $O(q^{7+1/4})$ | $\Omega(q)$ |
| 5.3 | $O(q^8)$ | $\Omega(q\log q)$ |

第三行使用 $2^{2b}=q^{1/4}$。第一行的常数增密来自 $M_*\ge2^{1/8}$ 且 $a=2^{-32/q}$。最后一行 $a=2^{-32}$ 的固定损失由 $M_*\ge2^{bq}$ 吸收。每一步都把原集合与所选平移后的 Bohr 集相交，再平移到原点。无非平凡三项等差数列的性质保持。

## 8. 迭代代价

相对密度不能超过一，全部对数增益至多 $\log(1/\alpha_0)\le q^2$。上表四类步骤的次数依次至多为 $O(q^2),O(q^2/\log q),O(q),O(q/\log q)$，故全程秩至多

$$
 1+O(q^8+q^9/\log q+q^{8+1/4}+q^9/\log q)=O(q^9/\log q).
$$

每一步的半径尺度至多增加 $13s$，包括从 $W$ 或 $T$ 用 2.2 到达尺度 $e+13s$ 的费用。以下给出足以确保每次正则化都能进行的具体常数。令 $C=2^{170}$，四类步骤的增益单位 $g$ 依次为 $1,b,q,qb$，秩代价 $r$ 依次为 $q^6,q^7,q^7 2^{2b},q^8$。在第 7 节对 $Z$ 用 2.2 时可取 $H=1+(2^{14}q^4+1)2^{24}U$，对 $X$ 取 $H=2^{14}q^4$。于是 $(H+1)D^2\le2^{160}r$，所需 $m\le Cr$。因 $q\ge2^{64}$，这至多为 $J=q^{32}$。新增秩也至多为 $Cr$。

增密前后的相对密度 $\alpha,\alpha_1$ 满足

$$
 2^g\alpha^{65536}\le\alpha_1^{65536}.
$$

直接增密时用 $(1+\xi)^{65536}\ge2$。其余情形由 (13) 有 $\alpha_1/\alpha\ge(99/100)w(\Lambda)$。第一种情形 $w(\Lambda)\ge(1-5\eta)(127/128)(17/16)\ge33/32$，故 $(99w(\Lambda)/100)^{64}\ge2$。第二、三、四种情形分别有 $2^g\le 2^k w(\Lambda)$，其中 $k=0,1,33$。因 $g\ge 2(k+1)$，$(99w(\Lambda)/100)^{64}\ge 2^g$。见 [Survey](../../formal/PathWeaverFormal/Roth/Survey.lean) 和 [Lift](../../formal/PathWeaverFormal/Roth/Lift.lean)。

对任一已完成的前缀，乘起来得 $\sum g\le65536 q^2\le Cq^2$。每类都满足 $br\le q^7g$。所以当前秩 $d\le 1+C^2 q^9\le q^{20}$。加入一次新的频率也至多 $2q^{20}$，故 2.1 的条件始终成立。这就排除了用最终秩界来预设每步可行性的循环论证。由于每一步都有 $g\ge1$，迭代必须停止。最终用于停止判定的 $B_1'$ 半径至少为 $2^{-O(q^2\log q)}$。由 2.1、停止条件和上面的精确累计秩 $O(q^9/\log q)$，

$$
 n\,2^{-O(q^{11})}\le |B_1'|< 2^{4+2q^2}.
$$

所以 $\log M\le\log n=O(q^{11})$。按 $q$ 的取法，$q^2=O(\log(12M/|E|))$，从而 $\log(12M/|E|)\gg(\log M)^{2/11}$，吸收固定因子即得 (1)。

### 8.1 形式化结论

[Stage](../../formal/PathWeaverFormal/Roth/Stage.lean) 给出单步二选一。[Iteration](../../formal/PathWeaverFormal/Roth/Iteration.lean) 在剩余增益预算上归纳，给出长度为 $t$ 的有限记录。取 $u=6(e+2s+2)$，得到

$$
 \sum g\le C q^2,\quad
 d\le1+C\sum r,\quad
 u\le Cb(t+1),\quad
 M\le2^{Cq^2+du}.
$$

[Embed](../../formal/PathWeaverFormal/Roth/Embed.lean) 将整数区间嵌入上述群，构造出 [RothBudget](../../formal/PathWeaverFormal/RothBudget.lean) 中的全部输入。令 $\ell(x)=\lfloor\log_2 x\rfloor$，$K=C+(1+C^2)C(C+1)$，$K'=(K+1)^2(2^{128})^{11}$。[Roth.Main](../../formal/PathWeaverFormal/Roth/Main.lean) 的无条件定理为

* 若 $E$ 无三项等差数列且非空，则 $\ell(M)^2\le K'(\ell(M)+5-\ell(|E|))^{11}$，见 `Roth.three_free`。
* 若 $N>0$，则 $\ell(N)^2\le K'(\ell(h(N))+5)^{11}$，见 `Roth.lower`。

整数中的 $5$ 吸收从区间到群的常数及舍入。取 $L=\ell(M)+5-\ell(|E|)$ 时，$12M\le 2^L|E|$。在着色情形取 $L=\ell(h(N))+5$ 即可。两次都可取 $L\le q^2\le 2^{128}L$，再用 $(q^{11})^2=(q^2)^{11}$。从这些整数式到实数渐近式只需取正根并吸收常数。

形式化使用项目内基于有理数柯西列的有序域、复数以及三次幂阶单位根，参见 [Cauchy](../../formal/PathWeaverFormal/Roth/Cauchy.lean)、[Bisection](../../formal/PathWeaverFormal/Roth/Bisection.lean)、[Primitive](../../formal/PathWeaverFormal/Roth/Primitive.lean)。无需 Mathlib 或外部数论前提。上述两条主定理的 `#print axioms` 均只列 `propext`、`Classical.choice` 和 `Quot.sound`。在 `formal` 目录执行 `lake build PathWeaverFormal.Roth.Main` 可构建该证明链。

## 9. 与原题的距离

下界中的 $2/11$ 与[整数格薄球壳上界](THIN-SHELL.zh-CN.md)的 $3/4$ 之间仍有差距。这一论证使用了单个三项等差数列自由集的性质。对所有颜色之间的冲突作进一步利用，仍需新的论证。
