# 变阶筛选、倍频计数与三项等差数列自由集

2026-12-20 · Erdős 第 160 号问题 · 研究手稿 · 待独立审阅

## 1. 结论和证明思路

本文所有对数以 $2$ 为底，$\ell(x)=\lfloor\log x\rfloor$。令 $E$ 是 $\{0,\ldots,M-1\}$ 的一个非空子集，且不含正公差的三项等差数列。本文证明

$$
 \boxed{\log M\ll L^4(1+\log L),\qquad L=\log(12M/|E|).} \tag{1}
$$

给 $[N]=\{0,\ldots,N-1\}$ 着色，使每条正公差四项等差数列至少有三色，最少颜色数记作 $h(N)$。令 $M=\lceil 2N/3\rceil$。在 $[M]$ 中的三项等差数列 $x,y,z$ 满足 $3z<2N$，第四项 $(3z-x)/2<N$。若前三项同色，四项至多两色。故可在 $[M]$ 中取点数至少 $M/h(N)$ 的一个色类作 $E$。应用 (1) 得

$$
 \boxed{\log h(N)\gg\left(\frac{\log N}{\log\log N}\right)^{1/4}.} \tag{2}
$$

在换元时可以先分出 $\log(12h(N))>\log N$ 的情形，此时 (2) 直接成立。该归约只需要单色类约束。原题的非空分组阈值是 $h(N)-1$，见 [PairConflict.original_threshold](../../formal/PathWeaverFormal/PairConflict.lean)。本文尚未给出与上界匹配的增长阶。

这里继续使用 [Raghavan 的自相关与筛选方法](https://arxiv.org/pdf/2603.27045)、[公开研究记录第 33 条](https://github.com/555tery/quandle-orbit-series/issues/135)中讨论的多层筛选与抽样思路，以及本仓库的[局部能量极值](ROTH-ENVELOPE.zh-CN.md)和[迭代平滑](ROTH-RESTART.zh-CN.md)。下文重新给出所需引理和推导，不把外部定量结论作为假设，也不作优先权声明。

证明采用一张联合记录，把所有满足峰值和傅里叶支配条件的概率密度一起比较。峰值上限越高，记录时扣分越多。若平滑后仍未能增密，就能用较低的峰值上限获得更高的分数，与稳定区间的选择冲突。

在[联合能量记录](ROTH-CLUSTER.zh-CN.md)的基础上，这里改用带有有理函数的扣分，同时控制参照损失前后的分数。这个双向估计允许按行的命中概率调整筛选矩阶，先用少量样本缩小平移像的候选集，再在较小的候选集中匹配更长的元组。每一轮只支付一个统一的上界。

[此前的形式化](../../formal/PathWeaverFormal/Roth/Refine/Main.lean)在式 (1) 右侧还有一个 $1+\log(1+\log L)$ 因子，来自抽样轮数。本文将抽样精度提高，得到大量接近满值的傅里叶系数。把二进倍频成组加入乘积估计，提取频率时每组只付一个频率的秩。组长足以抵消抽样轮数。为控制短整数关系中的系数，还需一个在循环群中同时取根的引理。

## 2. 局部工具

在奇阶循环群 $G=\mathbb Z/n\mathbb Z$ 上用均匀概率。用 $\mathbb E_X$ 表示对非空集合 $X$ 均匀平均，$\mu_X=n1_X/|X|$。卷积为 $(f*g)(x)=\mathbb E_y f(y)g(x-y)$，自相关为 $(f\circ f)(x)=\mathbb E_y f(y)f(y-x)$。设 $\chi_k(x)=e^{2\pi ikx/n}$，傅里叶系数为 $\mathbb E_x f(x)\overline{\chi_k(x)}$。下文用的反演、Parseval 等式和卷积公式都由 $\sum_k\chi_k(x)=n1_{x=0}$ 展开得到。

取整数 $b\ge8$，本节起记
$$
 q=2^{32b},\qquad L_0=q^2,\qquad s=1024b+1,\qquad J=2^{s-1}=q^{32},\qquad
 \eta=2^{-10},\quad \xi=2^{-16}.
$$
取长度 $d$ 的频率表 $\Gamma$，记 $g_k(x)=|\chi_k(x)-1|$。Bohr 集 $B(\Gamma,\rho)$ 由对所有 $k\in\Gamma$ 满足 $g_k(x)\le\rho$ 的点组成。称 $d$ 为秩。对任意正半径，$|B(\Gamma,2\rho)|\le 2^{6d}|B(\Gamma,\rho)|$。事实上，将前一集合的每个 $\chi_k-1$ 的两个实坐标所在区间 $[-2\rho,2\rho]$ 各八等分，取最大一格，减去格内某点，结果落入后一集合。故当 $\rho\ge2^{-e-1}$ 时

$$
 n\le2^{6d(e+2)}|B(\Gamma,\rho)|. \tag{3}
$$

对非负整数尺度 $e$，在 $[2^{-e-1},2^{-e}]$ 选半径 $\rho$，使半径增加 $\Delta_e=2^{-e-s}$ 后大小至多增加 $\xi$ 比例，称所得集合正则。将原集、增加 $\Delta_e/2$ 和增加 $\Delta_e$ 的集分别记为 $B,B^{1/2},B^+$。若 $65536(6d+1)\le J$，则从区间左端开始走 $J$ 步，必有一步可用，否则由 $(1+\xi)^{65536}\ge2$ 违反倍增界。以下总秩至多 $2q^{20}$，满足此条件。

**局部大谱引理。** 取尺度 $e$ 的正则集 $B$ 和 $Z\subseteq B^{1/2}$，设 $|B|\le2^H|Z|$，$m_0=32(H+3)\le J$。给定 $0\le l\le b$，可在尺度 $e+5s$ 取正则集 $D$，至多追加 $m_0$ 个频率，使

$$
 g_k(x)\le2^{-10-l}\qquad
 (x\in D,\ |\widehat{\mu_Z}(k)|\ge1/2). \tag{4}
$$

证明如下。取同频率表、尺度 $e+2s$ 的正则集 $V$，令 $\Lambda=\{k:|\widehat{\mu_V}(k)|\ge1/2\}$。在 (4) 的目标频率中取极大子集，使其所有非平凡的系数属于 $\{-1,0,1\}$ 的线性组合都在 $\Lambda$ 外。若能取到 $m_0$ 个这样的频率，按这 $m_0$ 项构造
$$
 P=\prod_k(1+v_k),\qquad v_k(x)=\operatorname{Re}(\overline{c_k}\chi_k(x))/4,\quad
 c_k=\mathbb E_Z\chi_k.
$$
记 $a_k=|c_k|^2\ge1/4$。有 $\mathbb E_Zv_k=a_k/4$ 且
$(1+v_k)(1-v_k)\ge1-a_k/16\ge(1+1/32)(1-a_k/4)$。在 $Z$ 上取几何平均，用 $1-v_k$ 的几何平均至多 $1-a_k/4$，再相乘，得 $\mathbb E_ZP\ge(1+1/32)^{m_0}\ge2^{H+3}$。

另一方面，令 $Y$ 为在 $B^+$ 中均匀选的点加上 $m_0$ 个独立的 $V$ 中的均匀点。由于 $m_0\,2^{-e-2s}\le\Delta_e/2$，对每个 $z\in Z$ 都有 $\Pr(Y=z)=1/|B^+|$。$P$ 的展开中常数项为一，其他字符在 $Y$ 上期望的模至多 $2^{-m_0}$，系数绝对值之和至多 $(5/4)^{m_0}$。于是 $\mathbb EP(Y)\le2$，从而 $\mathbb E_Z P\le2|B^+|/|Z|\le2^{H+2}$，矛盾。

追加选中的频率。由极大性，目标频率都是一个 $\Lambda$ 中的元素加上至多 $m_0$ 个带符号的新增频率之和。若 $x\in D$，则 $y=2^i x$ 对表中的频率满足 $g_k(y)\le2^{-e-4s}$，其中 $0\le i\le2l$。故 $V,V+y\subseteq V^+$，比较两个字符和可得对 $k\in\Lambda$ 有 $g_k(y)/2\le2\xi$。其余频率合计影响至多 $m_0\,2^{-e-4s}\le\eta/2$，故所有目标频率满足 $g_k(y)\le\eta$。在此范围内 $|1+\chi_k(y)|\ge3/2$，故 $g_k(y)\le(2/3)g_k(2y)$。迭代 $2l$ 次即得 (4)。

### 2.1 接近满值的谱

这里只处理循环群。取 $0\le\nu\le L_*=2+\ell b+1\le b$，置
$$
 a=\lfloor\nu/4\rfloor+1,\qquad R_*=(2^a)!,\qquad
 \Delta=\{k:2^{\nu+1}(1-|\widehat{\mu_Z}(k)|)\le1\}.
$$
有 $R_*\le2^{a2^a}\le2^{256b}$，因为 $a2^a\le2^{2a}\le 2^{4+\ell b+1}\le32b$。沿用刚才的 $B,Z,V,\Lambda,H,m_0$，并假设 $a\mid m_0$。下面证明可在尺度 $e+5s$ 得到正则集 $D$，秩至多为原来的秩加上 $m_0/a+2$，且
$$
 g_k(x)\le2^{-10-\nu}\qquad(k\in\Delta,\ x\in D). \tag{4a}
$$
新频率表可以替换旧表。后续只需要秩和这里的相位估计。

对每个 $k\in\Delta$ 考察整串 $k,2k,\ldots,2^{a-1}k$。每个频率在 $Z$ 上的系数模都至少为 $1/2$。事实上，对 $|z|=1$ 有 $1-\operatorname{Re}(z^2)\le4(1-\operatorname{Re} z)$。把 $z=\chi_k(x-y)$ 对 $x,y\in Z$ 平均，得
$$
 1-|\widehat{\mu_Z}(2^i k)|^2
 \le 2^{2i+1}(1-|\widehat{\mu_Z}(k)|).
$$
$i=0$ 直接用定义，否则 $i\le\nu/4$ 使右侧至多 $1/2$。

逐串加入这些频率，要求所有非平凡带符号组合都落在 $\Lambda$ 外，允许系数为零。第 2 节的乘积证明说明这类表长严格小于 $m_0$，故极大表的首项列表 $Y$ 长度小于 $m_0/a$。若未能再加入 $k$ 的整串，关系中新串的系数为 $\sum_{i<a}\sigma_i2^i$，其中 $\sigma_i\in\{-1,0,1\}$。因最大非零位超过所有较小位绝对值之和，此数非零。取相反数也保持 $\Lambda$，故对每个 $k\in\Delta$ 都有
$$
 i k=\lambda_0+\sum_{\omega\ {\rm 已选}}\sigma_\omega\omega,\qquad
 1\le i<2^a,\quad \lambda_0\in\Lambda .
$$

### 2.2 循环群中的取根

给定 $m\ge1$ 和任意频率表 $F$，存在长度 $|F|+2$ 的表 $F'$，对 $m\delta\le1/2,\ \delta\ge0$ 满足
$$
 \big(\forall k\in F',\ g_k(x)\le\delta\big)
 \ \Longrightarrow\
 \exists y,\quad x=my,\qquad g_k(y)\le(1+m)\delta\quad(k\in F).
$$
为证明它，取落在 $mG$ 中的最小正整数代表 $d$，允许取 $n$，所以 $d\mid m,\ d\mid n$。这是因为 $m,n$ 分别除以 $d$ 后的余数仍在 $mG$ 中。写 $t=n/d$，选 $h$ 使 $mh=d$。用 $t,h$ 和所有 $\lfloor k/m\rfloor$ 作为新频率，其中 $k$ 用 $0,\ldots,n-1$ 表示。

$\chi_t(x)$ 是 $d$ 次单位根，且与 $1$ 距离至多 $\delta$。它的前 $d$ 个幂从零次起与 $1$ 距离都至多 $d\delta\le1/2$。这些幂之和不为零，故 $\chi_t(x)=1$，即 $x=du$。写 $y_0=hu,\ y_j=y_0+jt$，均有 $my_j=x$ 及 $g_d(y_j)=g_h(x)\le\delta$。对
$$
 K_d(y)=\sum_{i=0}^{d-1}\chi_i(y)
$$
有 $d^{-1}\sum_{j=0}^{d-1}K_d(y_j)=1$，因为 $0<i<d$ 时 $\chi_i(t)$ 是非平凡的 $d$ 次单位根。取 $\operatorname{Re}K_d(y_j)\ge1$ 的 $y=y_j$。由 $(\chi_1(y)-1)K_d(y)=\chi_d(y)-1$ 得到 $g_1(y)\le\delta$。把 $k$ 分成 $m\lfloor k/m\rfloor$ 及余数两部分，即得所需结论。这一证明允许 $m,n$ 有公因子。

取 $F=\Gamma$ 接上 $Y$，$m=R_*$，在 $F'$ 上调节出尺度 $e+5s$ 的正则集 $D$。对 $x\in D$ 应用取根引理，所得 $y$ 满足 $g_k(y)\le2^{-e-4s}$ 对全部 $k\in F$ 成立。第 2 节的逐次倍增论证给出
$$
 g_{\lambda_0}(y)\le 2^{-11-\nu-256b}\quad(\lambda_0\in\Lambda).
$$
确切地说，对 $0\le i\le2(\nu+256b+1)\le s$，有 $g_k(2^iy)\le 2^{-e-3s}$ 对 $k\in\Gamma$ 成立，故 $V+2^iy\subseteq V^+$。于是 $g_{\lambda_0}(2^iy)\le4\xi$，再从高位倍数降回 $y$ 即可。表中各倍频对 $y$ 的影响之和至多 $m_0 2^a 2^{-e-4s}\le2^{-11-\nu-256b}$。第 2.1 节的关系给出 $g_{ik}(y)\le2^{-10-\nu-256b}$。由于 $i\mid R_*$，
$$
 g_k(x)=g_{ik}((R_*/i)y)\le R_*g_{ik}(y)\le2^{-10-\nu},
$$
这就证明了 (4a)。

## 3. 初始能量

取严格大于 $2M$ 的最小三的幂 $n\le6M$，将 $E$ 嵌入 $G$。非平凡三项等差关系不会因取模而新增。假设 $12M\le2^{L_0}|E|$。从频率表 $\{0\}$、尺度零和集合 $E$ 开始，每步在尺度 $e$ 的正则集 $B$ 内有无非平凡三项等差数列的集合 $A$，相对密度 $\alpha\ge2^{1-L_0}$。取同一频率表、尺度分别为 $e+2s,e+4s$ 的正则集 $B',B''$。若 $|B'|<2^{2L_0+4}$，迭代终止。

若在 $B'$ 或 $B''$ 某个平移内，$A$ 的相对密度至少为 $(1+\xi)\alpha$，则取交集并平移，直接增密。否则，存在 $t$ 使 $A-t$ 在两集合中的相对密度均至少 $(1-\eta)\alpha$。事实上 $t$ 在 $B^+$ 上平均时两者的均值都为 $|A|/|B^+|$，因为 $A-B',A-B''\subseteq B^+$。取两者之和达到平均值的点，再用各自的上界即得。

令 $A'=(A-t)\cap B'$，$\alpha'=|A'|/|B'|$，$\beta=|B'|/n$，$C=2\cdot((A-t)\cap B'')$，这里 $2\cdot$ 表示逐点倍乘。于是 $\alpha'\ge 2^{-L_0}$，且 $C\subseteq2\cdot B''$，$|C|\ge2^{-L_0}|B''|$。将原表逐项乘以群内的 $2^{-1}$，取尺度 $e_W=e+6s$ 的正则集 $W$。

**高矩。** 置 $F=\beta(\mu_{A'}\circ\mu_{A'})$，$p=16L_0$。有
$$
 \mathbb E_{x,y\in W} F(x-y)^p\ge(5/4)^p. \tag{5}
$$
令 $B_0=(B')^+$，$f_0=\mu_{A'}-\mu_{B_0}$，$g=\beta(f_0\circ f_0)$，$u=\beta(f_0*f_0)$。对 $z\in 2\cdot B''$ 或 $z\in W-W$，有 $B'\pm z\subseteq B_0$，这是因为 $g_k(z)$ 在原频率上分别至多 $2\cdot2^{-e-4s}$ 或 $4\cdot2^{-e-6s}$。写 $\rho=|B'|/|B_0|\ge15/16$。由 $B_0=-B_0$ 及 $B'\subseteq B_0\cap(z+B_0)$，有
$$
 15/16\le \rho\le 2\rho-\beta(\mu_{B_0}*\mu_{B_0})(z)\le2\rho-\rho^2\le1.
$$
对 $z\in C$，在 $A'$ 中两点之和为 $z$ 的唯一有序表示来自中项本身，故 $\beta(\mu_{A'}*\mu_{A'})(z)=1/((\alpha')^2|B'|)\le1/16$。展开即有 $u\le-7/8$ 于 $C$ 上，且 $|1+g-F|\le1/8$ 于 $W-W$ 上。

固定 $t_0\in G$，令
$$
 L_x=(1,(\sqrt{\beta/n}\,f_0(i+x))_i),\qquad
 R_y=(1,(-\sqrt{\beta/n}\,f_0(t_0-y-i))_i).
$$
同侧内积均为 $1+g(x-y)$，异侧为 $1-u(t_0+x-y)$。对两个 $p$ 次张量幂在 $W$ 上的均值作内积，其值至多为共同的平方范数。因此
$$
 \mathbb E_{W,W}(1-u(t_0+x-y))^p\le\mathbb E_{W,W}(1+g(x-y))^p.
$$
对 $t_0\in 2\cdot(B'')^+$ 平均。因 $C-(W-W)\subseteq 2\cdot(B'')^+$ 且 $p$ 为偶数，左边至少为 $2^{-L_0-1}(15/8)^p$。右边至多为 $(9/8)^p((5/4)^p+\mathbb E_{W,W}F^p)$。结合 $(4/3)^3\ge2$ 和 $p\ge3(L_0+2)$ 即得 (5)。

**筛选。** 以下允许 $f$ 为任一非负概率密度，即 $\mathbb E f=1$。假定 $\beta\|f\|_\infty\le2^h$，记
$$
 F_f(x)=\beta(f\circ f)(x),\quad w_f(k)=\beta|\widehat f(k)|^2,\quad
 M_f(X)=\mathbb E_{x,y\in X}F_f(x-y)=\sum_k w_f(k)|\widehat{\mu_X}(k)|^2 .
$$
以下写 $F$ 代表当前的 $F_f$。有 $0\le F\le2^h$。对非空 $X,Y$，若 $r\ge1$ 为整数，$T=\mathbb E_{X,Y}F(x-y)^r\ge1$，则可取 $X'\subseteq X,Y'\subseteq Y$，各保留至少 $2^{-hr-2}$ 比例，使
$$
 T\le2(\mathbb E_{X',Y'}F(x-y))^r,\qquad
 (\mathbb E_{X',Y'}F(x-y))^2\le M_f(X')M_f(Y'). \tag{6}
$$

第二式由傅里叶展开与柯西不等式得到。证明第一式，取 $K_0=2^h/\beta$。一次独立检查取均匀 $s_0\in G$，以 $f(s_0+x)/K_0$ 为左侧点 $x$ 通过概率，右侧同理，用两侧独立的均匀随机数。重复 $r$ 次取交，所得保留比例为 $a,b'$。单侧期望均为 $K_0^{-r}$，乘积期望为 $T/(\beta K_0^2)^r$。按 $ab'$ 加权抽取检查后，任一侧保留比例低于 $2^{-hr-2}$ 的总概率至多 $1/2$。若在保留的两集合内独立均匀抽点，则其边缘分布为原点对分布乘 $F^r/T$。因此在新分布下 $F^{-r}$ 的期望至多为 $1/T$，零值点对无质量。条件化于两侧都够大后期望至多为 $2/T$，再选一组检查并用凸性即得第一式。Lean 中的 $f$ 都有有理值，检查用整数表精确实现。

初始 $f=\mu_{A'}$、$h=L_0$。由 (5)、(6) 可取 $X\subseteq W$，有 $|W|\le2^{16L_0^2+2}|X|$ 和 $M_f(X)\ge2^{-1/p}(5/4)>9/8$。这里及以后，用 $d$ 表示相对 $W$ 的大小损失上界，即 $|W|\le2^d|X|$。

## 4. 联合记录与稳定区间

### 4.1 峰值上限和分数

令  $\lambda=\ell b+1,\ L_*=2+\lambda$。取全部重启精度 $\nu\in\{0,1,\ldots,L_*\}$，均不超过 $b$。抽样精度取 $l=2\nu$。定义

$$
 \epsilon=2^{-10-l},\quad K=2^{22+l},\quad K\epsilon=4096,
 \quad P=2^{19+\nu},\qquad h_j=2^{64j}\quad(0\le j\le b).
$$

考虑所有非负有理值概率密度 $f$ 和所有 $j$，满足
$$
 \beta\|f\|_\infty\le2^{h_j},\qquad w_f(k)\le w_{\mu_{A'}}(k)\quad(k\in G).
$$
可取 $j=b,f=\mu_{A'}$。任意非空集合 $D$ 给出的平滑密度 $f(x)=\mathbb E_{z\in D}\mu_{A'}(x+z)$ 也满足第二个条件。对非空 $X$，称 $|W|\le 2^d|X|$ 时损失至多 $d$。

沿用 $W$ 的频率表和半径 $\rho_W$，令
$$
 W(z)=B(\Gamma_W,\rho_W+z2^{-e_W-2s})\qquad(0\le z\le q^{20}).
$$
这些集合均在 $W^{1/2}$ 中。对 $R=W(z)$ 记
$$
 Z_l(d,R)=\max\Big(\{0\}\cup
 \{i\in\mathbb N:\ \exists j,f,X,\ X\subseteq R,\ |W|\le2^d|X|,\ 
 2^{i+Pj}\le M_f(X)^K\}\Big). \tag{7}
$$

约定 $j,f$ 满足上面的两个条件，$X$ 总是非空。这里取的是有界整数集的最大值，因为 $M_f(X)\le2^{h_j}$，所以 $Z_l\le h_b K$。分数随 $d,z$ 单调不减。取
$$
 D_0=2^{70+128b},\quad D_1=2^{84+128b},\quad D_2=2^{96+128b}.
$$
所有偶数 $0\le l\le2L_*$ 及 $0\le d\le D_2$ 的分数之和至多 $(D_2+1)(L_*+1)h_b2^{22+2L_*}<q^{20}$。因此有相邻的 $R=W(z),R^+=W(z+1)$，各精度的全部记录都没有变化。以下省略 $R$。在 $\Gamma_W$ 上取尺度 $e_W+3s$ 的正则集 $T_0$。有 $|R^+|\le2|W|$，且 $R+T_0,R+T_0-T_0\subseteq R^+$。

### 4.2 两档精度

写 $A_l=2^{19+l}$，故 $K=8A_l$。令 $C_0=2^{44+64b}$，按下表选 $l,E_0,R_0,D$。

| 条件 | $l$ | $E_0$ | $R_0$ | $D$ |
|---|---|---|---|---|
| $Z_0(D_1)\ge A_0$ | $0$ | $D_1$ | $2^{92+128b}$ | $D_2$ |
| $Z_0(D_1)< A_0$ | $2L_*$ | $D_0$ | $2^{78+128b}$ | $D_1$ |

记 $A=A_l,\ Z=Z_l,\ S=2^{28+l+64b}$。若 $l=0$ 取 $V_0=2^{10}$，否则取 $V_0=2^{18+l}$。两档均有
$$
 Z(E_0)\ge A,\qquad 256E_0\le R_0,\qquad 8R_0\le D\le256R_0,\qquad
 C_0(A+Z(D))\le R_0. \tag{8}
$$
并且对 $A\le I\le A+Z(D)$ 有
$$
 8SV_0 I^2\le C_0 I^2+R_0 A .
$$

粗档用 $A+Z(D)\le 2^{23+64b}$ 及 $8SV_0\le C_0$ 即得。细档的初始分数用第 3 节的集合，因 $(9/8)^{32}\ge2^5$ 且 $Pb\le K/32$，得 $Z(E_0)\ge A$。若 $Z(D)>0$，取实现它的 $j,f,X$。同一个见证在粗档满足
$$
 Z(D)+Pj\le 2^l(Z_0(D)+2^{19}j+1)\le 2^l 2^{19}(b+1)\le 2^{19+2l},
$$
这里用 $D=D_1$ 和 $b<2^l$，把粗档的能量上界取 $2^l$ 次幂。故 $A+Z(D)\le2^{20+2l}$，并有 $8SV_0 I^2\le 2^{89+6l+64b}\le R_0 A$。

### 4.3 在最大值两侧比较

在 $0\le d\le D$ 选取使下式最大的整数 $d$。
$$
 C_0 Z(d)-d-\left\lfloor\frac{R_0 A}{A+Z(d)}\right\rfloor .
$$
置 $i=Z(d),\ I=A+i$，再取
$$
 v=\left\lfloor\frac{C_0 I^2+R_0 A}{8SI^2}\right\rfloor,\qquad w=Sv.
$$
于是 $v\ge V_0$，$8wI^2\le C_0I^2+R_0A\le16wI^2$。下面使用的各条估计为
$$
 7A\le8i,\quad d+Iw\le D,\quad DA\le4096wI^2,\quad Z(d+w)=i, \tag{9}
$$
$$
 \begin{aligned}
 Z(d+rw)&<i+r &&(1\le r\le i),\\
 Z(s')+2r&\le i &&(4r\le i,\ s'+64rw+1<d).
 \end{aligned} \tag{10}
$$

先与 $E_0$ 比较。若 $8i<7A$，必有 $\lfloor R_0A/I\rfloor\le R_0/2+E_0$，但 $R_0A/I>8R_0/15$，与 (8) 及 $R_0\ge256$ 矛盾。比较还给出 $d\le C_0 i+E_0+R_0\le3R_0$，而 $8wI\le C_0 I+R_0A/I\le2R_0$，得 $d+Iw\le D$。第三个不等式由 $D\le256R_0$ 和宽度的下界直接得到。

对于 (10) 第一式，若 $Z(d+rw)\ge i+r$，由最大性、取整误差不超过一和 $I+r\le2I$ 得
$$
 rw+1\ge r\left(C_0+\frac{R_0A}{I(I+r)}\right)\ge4rw,
$$
矛盾。取 $r=1$ 并用单调性得到 (9) 的等式。对于第二式，若 $Z(s')>i-2r$，令 $J'=A+Z(s')\ge I/2$。再用最大性得
$$
 d-s'\le 1+(i-Z(s'))\left(C_0+\frac{R_0A}{IJ'}\right)
 \le1+64rw ,
$$
亦矛盾。

### 4.4 选取参照集合

固定实现分数 $i$ 的 $j,f,X$，记 $h=h_j,\ M_*=M_f(X)$。由 $10i\ge K$ 及 $(17/16)^{10}<2$，得 $M_*\ge17/16$。此后把 $v$ 乘以 $h_b/h$，把 $S$ 改为 $64hK$，保持 $w=Sv$ 不变。设 $e_1=d+w$。由 (7)，对非空 $H\subseteq R^+$，只要损失至多 $r\le D$，就有
$$
 M_f(H)^K<2^{Z(r)+Pj+1}.
$$
特别地当 $r=e_1$，有 $M_f(H)^K\le2M_*^K$，故 $M_f(H)\le(1+\epsilon)M_*$，这里用 $(1+\epsilon)^K\ge1+K\epsilon$。

## 5. 两种矩估计

### 5.1 抽取高均值部分

令 $\delta=1/(4K)=2^{-24-l}$，$a=(1-2\delta)M_*$。于是
$$
 1\le a\le M_*\le (1+\epsilon)a,\qquad M_*^K\le2a^K.
$$
最后一步用了 $(1-2\delta)^K\ge1/2$。故第 4.4 节中损失至多 $e_1$ 的任意 $H\subseteq R^+$ 都满足 $M_f(H)^K\le4a^K$。

记 $P_X(y)=\mathbb E_{x\in X}F(y-x)$，取
$$
 Y=\{y\in X: P_X(y)\ge(1-\delta)M_*\}.
$$
由于 $P_X\le2^h$ 且在 $X$ 中均值为 $M_*$，有 $|Y|\ge\delta\,2^{-h}|X|$。记 $c=d+24+l+h$，则 $Y$ 的损失至多 $c$。设 $u=2v$。由 $S=64hK$ 及 $v\ge V_0$ 得
$$
 c+10+l+h(uK+1)+2\le e_1. \tag{11}
$$

### 5.2 中心化

对 $Z'\subseteq R^+$，假定损失至多 $c+10+l$。对 $r=uK$ 或 $uK+1$，用 (6) 于 $Z',Z'$，两侧所得集合在 (11) 规定的范围之内。由第 5.1 节，若原矩至少为一，便有某个 $b'\ge0$ 满足 $(b')^K\le4a^K$ 及 $\mathbb E_{Z',Z'} F^r\le 2(b')^r$。若原矩小于一则取 $b'=a$。由 $b'\le4a$ 得
$$
 \mathbb E_{Z',Z'} F^{uK}\le8^u a^{uK},\qquad
 \mathbb E_{Z',Z'} F^{uK+1}\le32^u a^{uK+1}. \tag{12}
$$
此处 $F$ 的输入是两个取样点的差。

用实向量 $v_x=(\sqrt{\beta/n}\,f(i+x))_{i\in G}$ 表示 $F(x-y)=\langle v_x,v_y\rangle$。令 $\bar v=\mathbb E_X v_x$，则
$$
 D(x,y)=\langle v_x-\bar v,v_y-\bar v\rangle
       =F(x-y)-P_X(x)-P_X(y)+M_* .
$$
对每个整数 $r\ge0$，$\mathbb E_{Y,Y}D^r$ 是 $\mathbb E_{y\in Y}(v_y-\bar v)^{\otimes r}$ 的平方范数，故非负。因为 $Y$ 上 $2P_X\ge M_*+a$，有 $a+D(x,y)\le F(x-y)$。这里 $a+D$ 允许为负，因此特意选奇次幂。把 $(a+D)^{uK+1}$ 展开，取 $u$ 个大小为 $K$ 的因子块中各选一次 $D$、其余选 $a$ 的项，其他项在平均后均非负。由 (12)
$$
 K^u a^{uK+1-u}\mathbb E_{Y,Y}D^u
 \le\mathbb E_{Y,Y}(a+D)^{uK+1}
 \le 32^u a^{uK+1}.
$$

取 $\theta=1-\epsilon/4$，用均匀样本 $y\in Y$ 检查一行 $x\in R^+$ 是否满足 $F(x-y)\ge\theta a$，记通过概率为 $P(x)$。若 $x,y\in Y$ 且检查失败，则 $D(x,y)\le-\epsilon a/4$。因 $u$ 为偶数，
$$
 \mathbb E_{x\in Y}(1-P(x))
 \le(128/(K\epsilon))^u\le2^{-2v}. \tag{13}
$$

### 5.3 将低均值行向参照点移动

称 $P_X(x)<(1-2\epsilon)a$ 的行为风险行。取风险行集合的任意非空子集 $Z'$，仍要求其损失至多 $c+10+l$。对 $x\in Z'$ 记 $u_x=(v_x+\bar v)/2$，$\sigma=1-\epsilon/3$。对 $x,z\in Z'$，
$$
 \langle u_x,u_z\rangle
 =\frac{F(x-z)+P_X(x)+P_X(z)+M_*}4
 \le \sigma^2\max(F(x-z),a).
$$
当 $F(x-z)\le a$ 时，用 $M_*\le(1+\epsilon)a$，右侧所需的数值关系为 $1-3\epsilon/4\le\sigma^2$。超过 $a$ 的部分在左侧的系数为 $1/4\le\sigma^2$。另一方面，对 $y\in Y$，只要检查成功，
$$
 \langle u_x,v_y\rangle=(F(x-y)+P_X(y))/2\ge\theta a.
$$
令 $r=uK$。由 (12)，$\mathbb E_{Z',Z'}\langle u_x,u_z\rangle^r\le \sigma^{2r}16^u a^r$，而 $\mathbb E_{Y,Y}\langle v_y,v_z\rangle^r\le8^u a^r$。对两组向量的 $r$ 阶张量均值用柯西不等式，得
$$
 (\theta a)^r \mathbb E_{x\in Z'}P(x)
 \le\mathbb E_{Z',Y}\langle u_x,v_y\rangle^r\le\sigma^r16^u a^r .
$$
由于 $\theta\ge(1+\epsilon/16)\sigma$，有 $\theta^K\ge32\sigma^K$。故 $\mathbb E_{Z'}P\le2^{-u}$。若通过概率超过 $2^{-v}$ 的风险行多于 $\epsilon |Y|$，则以全部这些行作 $Z'$ 就违背此界。所以
$$
 |\{x\in R^+:P_X(x)<(1-2\epsilon)a,\ P(x)>2^{-v}\}|\le\epsilon |Y|. \tag{14}
$$

## 6. 变阶矩和逐轮平移

### 6.1 任意概率层的行数

对 $0\le p\le l$ 记
$$
 a_p=2^p,\quad v_p=a_p^2 v,\quad U_p=2^{60+l-p+64j},\quad m_p=16U_p.
$$
由 $w=Sv$，有 $v_pU_p=2^{32}a_pw$。对整数 $t\ge1$，置
$$
 T=tv_pU_p,\qquad H_{p,t}=\{x\in R^+:P(x)\ge2^{-tv_p}\}.
$$
断言
$$
 |H_{p,t}|\le2^T|Y|. \tag{15}
$$

若 $c+1\le T$，直接用 $|R^+|\le2|W|\le2^{c+1}|Y|$。否则有 $T\le c\le d+w\le D$，取
$$
 r=\min(2^{16}t a_p,\lfloor i/4\rfloor),\quad
 e'=d+rw,\quad s'=e'+1-T.
$$
由 $i\ge7A/8$ 及 $A\ge2^{19}$，有 $r\ge65536$。由于 $rw\le2^{-16}T$，得到 $0\le s'$ 且 $s'+64rw+1<d$。此外
$$
 8t a_p^2\le r^2 .
$$
$r$ 等于第一项时显然。等于第二项时，(9) 给出 $2^{32}t a_pw A=TA\le4096w I^2$，而 $I=A+i\le15r$ 且 $a_p\le A$，也得所需不等式。置 $m'=\lfloor r/8\rfloor+1$，则 $tv_p\le m' rv$。

若 (15) 不成立，取矩阶 $Krv$。由 $\theta^{2^{10+l}}\ge1/2$ 得 $\theta^K\ge 2^{-4096}$，于是 $M_*^K\le2^{8192}(\theta a)^K$，故
$$
 \mathbb E_{H_{p,t},Y} F(x-y)^{Krv}
 \ge2^{-tv_p}(\theta a)^{Krv}\ge 2^{-(m'+8192)rv}M_*^{Krv}\ge1 .
$$
末步用了 $m'+8192\le i$。由 (6) 取 $H'\subseteq H_{p,t},Y'\subseteq Y$，交叉均值记为 $b'$，有 $M_*^K\le2^{m'+8193}(b')^K$。由 (11)、$hKv\le w$ 得 $c+hKrv+2\le e'$，故 $Y'$ 损失至多 $e'$。又因 $|H_{p,t}|>2^T|Y|$，$H'$ 损失至多 $s'$。由 (10) 有
$$
 \begin{aligned}
 2^{2(i+Pj)} &\le M_*^{2K}\le2^{2(m'+8193)}(M_f(H')M_f(Y'))^K\\
 &<2^{2(m'+8193)+Z(s')+Z(e')+2+2Pj}
 \le 2^{2(m'+8193)+2i-r+2+2Pj}.
 \end{aligned}
$$
因 $r\ge65536$ 这是矛盾，得 (15)。

### 6.2 每轮的样本

令 $B_*=2^{10}$ 当 $l=0$，否则令 $B_*=2^{66+l+64j}$。此数满足 $B_*\ge1/\epsilon$ 且 $\log B_*+3\le v$，细档还满足 $B_*\ge4m_0$。这里用到了细档 $v\ge2^{18+l}$ 和 $j\le b<2^l$。

在第 $p$ 轮从 $Y$ 独立均匀取 $m_p$ 个样本，至少一半检查通过时接受该行。由 (13) 和 Markov 不等式，$Y$ 上被拒绝的点数期望至多 $2\cdot 2^{-2v}|Y|\le|Y|/(4B_*)$。对 $2^{-(t+1)v_p}<P(x)\le2^{-tv_p}$ 的行，接受概率至多 $2^{m_p}P(x)^{m_p/2}\le2^{-4tv_pU_p}$，因为 $v_p\ge4$。因此 $R^+$ 中所有满足 $P(x)\le2^{-v_p}$ 却被接受的点数期望至多
$$
 \sum_{t\ge1}|H_{p,t+1}|2^{-4tv_pU_p}
 \le |Y|\sum_{t\ge1}2^{-(3t-1)v_pU_p}\le2^{-v_pU_p}|Y|\le|Y|/(4B_*).
$$
概率零的点没有贡献。由 Markov 不等式，至少一半样本元组同时使两种错误各至多 $|Y|/B_*$，称为合格元组。对每个合格元组，(15) 在 $t=1$ 时还给出 $R^+$ 中被接受的总行数至多 $2^{v_pU_p+1}|Y|$。

### 6.3 逐轮缩小候选集

按照 $p=l,l-1,\ldots,0$ 的顺序进行。初始的平移集合为 $T_0$，像的候选集为 $R^+$。一般地，若当前平移集合为 $T'$，候选集为 $Q$，需要对每个 $z\in T'$ 有
$$
 4m_p|\{y\in Y:y+z\notin Q\}|\le |Y|.
$$
第一次由包含关系自动成立。故对每个 $z$，至少四分之一的样本元组既合格，又在每个坐标加 $z$ 后落入 $Q^{m_p}$。若 $|Q|\le2^E|Y|$，由固定 $z$ 时平移为单射，有一个公共像和非空平移集合 $T''\subseteq T'$，满足
$$
 |T'|\,|Y|^{m_p}\le4|Q|^{m_p}|T''|,\qquad
 |T'|\le2^{2+Em_p}|T''|.
$$

取 $z_0\in T''$。若 $x\in Y$ 被 $z\in T''$ 对应的元组接受，则 $x+z-z_0\in R^+$ 被 $z_0$ 对应的元组接受，因为每项被检查的差相同。下一轮以 $T''$ 为平移集合，取 $z_0$ 对应的所有被接受行平移 $z_0$ 为候选集。它的大小至多 $2^{v_pU_p+1}|Y|$，对每个 $z\in T''$ 至多漏掉 $|Y|/B_*$ 个 $y+z$，故满足下一轮要求。粗档只有一轮，无需这项保证。

第一轮 $E=D+1$ 足够，此时 $m_l=2^{64+64j}$。往后用
$$
 v_{p+1}U_{p+1}m_p=2^{78+64j}Aw,\qquad Aw\le D\le D_2.
$$
因此每轮损失 $2+Em_p\le2^{180+128b+64j}$。取第 2.1 节的 $a_*=\lfloor\nu/4\rfloor+1$，则 $l+1=2\nu+1\le8a_*$，最后一轮留下的平移集合 $Z$ 满足
$$
 |T_0|\le2^H |Z|,\qquad H=2^{188+128b+64j}a_*-3. \tag{16}
$$

在最后一轮 $v_0=v$，除去被 $z$ 的元组拒绝的点、平移后被 $z_0$ 的元组接受的低概率风险行和 (14) 中全部高概率风险行，损失至多 $3\epsilon |Y|$。因此
$$
 \mathbb E_{z\in Z,x\in Y,y\in X} F(x-y+z-z_0)
 \ge(1-3\epsilon)(1-2\epsilon)a\ge(1-7\epsilon)M_*. \tag{17}
$$

## 7. 传递、增密和终止

写 $b_k=w_f(k)|\widehat{\mu_X}(k)\widehat{\mu_Y}(k)|$，$Q=2^{\nu+1}$，$\epsilon_0=2^{-10-\nu}$，则 $Q\epsilon=2\epsilon_0$。取第 2.1 节的 $\Delta$。由第 4.4 节的能量上界和 $2uv\le u^2+v^2$ 得 $\sum b_k\le(1+\epsilon)M_*$。对 (17) 作傅里叶展开并取绝对值。对 $\Delta$ 外的项用 $Q|\widehat{\mu_Z}(k)|<Q-1$，得
$$
 Q(1-7\epsilon)M_*\le Q\sum_k b_k|\widehat{\mu_Z}(k)|
 \le (Q-1)\sum_k b_k+\sum_{k\in\Delta} b_k .
$$
所以 $\sum_{\Delta} b_k\ge(1-16\epsilon_0)M_*$。

由 (16)，$m_0=32(H+3)$ 是 $a_*$ 的倍数且 $m_0\le q^{20}$。对 $T_0,Z$ 用 (4a)，可以在尺度 $e_W+8s$ 取得正则集 $D$，秩至多增加 $32(H+3)/a_*+2$。对所有 $k\in\Delta$ 有 $|\widehat{\mu_D}(k)|^2\ge1-2\epsilon_0$。取
$$
 f'(x)=\mathbb E_{z\in D}\mu_{A'}(x+z).
$$
于是 $w_{f'}(k)=w_{\mu_{A'}}(k)|\widehat{\mu_D}(k)|^2$。对 $\Delta$ 上每项用 $2uv\le u^2+v^2$，得
$$
 \max(M_{f'}(X),M_{f'}(Y))
 \ge (1-2\epsilon_0)(1-16\epsilon_0)M_*
 \ge (1-18\epsilon_0)M_* .
$$
第一步还用到了 $w_f\le w_{\mu_{A'}}$。两集合均在 $R$ 内且损失至多 $e_1$。

若 $j>0$，令 $g=h_{j-1}$。假定 $\beta\|f'\|_\infty\le 2^g$。由 $(1-18\epsilon_0)^{2^{4+\nu}}\ge1/2$ 得 $(1-18\epsilon_0)^K\ge2^{-2^{18+\nu}}$。因此上式中能量较大的集合与 $f'$ 可在 $j-1$ 层取得至少
$$
 i+Pj-2^{18+\nu}-P(j-1)\ge i+1
$$
的分数，与 $Z_l(e_1)=i$ 矛盾。故峰值超过 $2^g$。若 $j=0$，则 $\beta\|f'\|_\infty$ 至少为 $(1-18\epsilon_0)M_*\ge133/128$，取 $g=1$。选择 $D$ 的相应平移，取与 $A'$ 的交集再移回，仍无三项等差数列。其相对密度为 $\alpha_1=\alpha'\beta\|f'\|_\infty$，因 $\alpha'\ge(1-\eta)\alpha$ 有
$$
 2^g\alpha^{65536}\le \alpha_1^{65536}.
$$
第 3 节直接增密时取 $g=1$，也满足此式。故每次 $g\ge1$ 且 $\sum g\le65536 L_0$，迭代必停止。每轮新增秩满足
$$
 32(H+3)/a_*+2 = 2^{193+128b+64j}+2\le 2^{288+128b}g.
$$
因此临时的新增秩小于 $q^{20}$，正式保留的总秩连同初始频率至多 $1+2^{288+128b}\,65536 L_0\le q^{20}$。这验证了各处所需的正则化和大谱引理条件。每次尺度增加至多 $14s$，所以终止时
$$
 6(e+2s+2)\le 2^{40+\lambda+64b}.
$$
对停止时的 $B'$ 用 (3) 和 $|B'|<2^{2L_0+4}$，得
$$
 \log M\le 2^{352+\lambda+256b}. \tag{18}
$$

## 8. 整数形式和 Lean 文件

令 $P(x)=2^{353}(2^{512})^4(\ell(x)+8)x^4+1$。在 [Harmonics.Main](../../formal/PathWeaverFormal/Roth/Harmonics/Main.lean) 中证明了

* `three_free` 给出 $\ell(M)\le P(\ell(M)+5-\ell(|E|))$。
* `lower` 给出 $\ell(N)\le P(\ell(h(N))+5)$，适用于所有 $N\ge1$。

两个参数 $x$ 均满足 $12M\le2^x |E|$，后一个使用第 1 节的最大色类或最大三项等差数列自由集。取 $b=\max(8,\lfloor\ell(x)/64\rfloor+1)$，有 $x\le L_0\le2^{512}x$，$2^\lambda\le2b\le2(\ell(x)+8)$。代入 (18) 并用 $N\le 2M$ 即得。实数渐近式 (1)、(2) 是这两个整数结论的纸笔推论。两次 `#print axioms` 均仅列出 `propext`、`Classical.choice`、`Quot.sound`。

以下路径相对于 [formal/PathWeaverFormal/Roth](../../formal/PathWeaverFormal/Roth/)。

| 步骤 | 主要模块 |
|---|---|
| 正则化和局部大谱 | `Ball`、`Regular`、`Riesz`、`Chang`、`Restart/Extend` |
| 循环群取根 | `Harmonics/Divisor`、`Kernel`、`Lift` |
| 倍频计数和回代 | `Harmonics/Spectrum`、`Block`、`Greedy`、`Factor`、`Radius` |
| 初始高矩和一般筛选 | `HighMoment`、`Restart/Source`、`Restart/Sift` |
| 记录和宽度 | `Harmonics/Score`、`Penalty`、`Stage`、`Refine/Slope`、`Bend`、`Curve`、`Widths` |
| 中心化张量矩 | `Cluster/Tensor`、`Extract`、`Center`、`Stable`、`Deviation`、`Tilt`、`Profile` |
| 变阶筛选 | `Cluster/Rows`、`Refine/Moments`、`Refine/Rows` |
| 逐轮平移 | `Cluster/Samples`、`Bands`、`Errors`、`Refine/Tuples`、`Pool`、`Prices`、`Sampling`、`Shift` |
| 频率阈值和单轮输出 | `Refine/Send`、`Harmonics/Transfer`、`Charge`、`Rounds` |
| 迭代和区间归约 | `Restart/Stage`、`Restart/Iteration`、`Restart/Main`、`Harmonics/Volume`、`Harmonics/Main` |
