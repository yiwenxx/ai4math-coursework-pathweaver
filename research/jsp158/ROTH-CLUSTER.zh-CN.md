# 联合能量记录、混合张量矩与三项等差数列自由集

2026-12-20 · Erdős 第 160 号问题 · 研究手稿 · 待独立审阅

## 1. 结论和证明思路

本文所有对数以 $2$ 为底，$\ell(x)=\lfloor\log x\rfloor$。令 $E$ 是 $\{0,\ldots,M-1\}$ 的一个非空子集，且不含正公差的三项等差数列。本文证明

$$
 \boxed{\log M\ll L^4(1+\log L)^2,\qquad L=\log(12M/|E|).} \tag{1}
$$

给 $[N]=\{0,\ldots,N-1\}$ 着色，使每条正公差四项等差数列至少有三色，最少颜色数记作 $h(N)$。令 $M=\lceil 2N/3\rceil$。在 $[M]$ 中的三项等差数列 $x,y,z$ 满足 $3z<2N$，第四项 $(3z-x)/2<N$。若前三项同色，四项至多两色。故可在 $[M]$ 中取点数至少 $M/h(N)$ 的一个色类作 $E$。应用 (1) 得

$$
 \boxed{\log h(N)\gg\left(\frac{\log N}{(\log\log N)^2}\right)^{1/4}.} \tag{2}
$$

在换元时可以先分出 $\log(12h(N))>\log N$ 的情形，此时 (2) 直接成立。该归约只需要单色类约束。原题的非空分组阈值是 $h(N)-1$，见 [PairConflict.original_threshold](../../formal/PathWeaverFormal/PairConflict.lean)。本文尚未给出与上界匹配的增长阶。

这里继续使用 [Raghavan 的自相关与筛选方法](https://arxiv.org/pdf/2603.27045)、[公开研究记录第 33 条](https://github.com/555tery/quandle-orbit-series/issues/135)中讨论的多层筛选与抽样思路，以及本仓库的[局部能量极值](ROTH-ENVELOPE.zh-CN.md)和[迭代平滑](ROTH-RESTART.zh-CN.md)。下文重新给出所需引理和推导，不把外部定量结论作为假设，也不作优先权声明。

证明采用一张联合记录，把所有满足峰值和傅里叶支配条件的概率密度一起比较。峰值上限越高，记录时扣分越多。若平滑后仍未能增密，就能用较低的峰值上限获得更高的分数，与稳定区间的选择冲突。

每个稳定区间还要控制此前的分数。细刻度采用分段线性扣分。每次超过规定的分数就将刻度放宽一倍，并把下一段搜索范围减半。最后的粗刻度用区间宽度的求和估计。正常行的漏判用中心化张量估计，低均值行的误判则把向量和参照均值各取一半，再应用张量估计。这允许矩阶只随所需精度的倒数线性增长。最后采用多数表决，避免把一次失败计为整行失败。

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

令  $\lambda=\ell b+1,\ L_*=2+\lambda$。取全部精度参数 $l\in\{0,1,\ldots,L_*\}$，均不超过 $b$。在精度 $l$ 下定义

$$
 \epsilon=2^{-10-l},\quad K=2^{22+l},\quad K\epsilon=4096,
 \quad P=2^{19},\qquad h_j=2^{64j}\quad(0\le j\le b).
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
 D_0=2^{70+128b},\quad D_1=2^{88+128b},\quad D_2=2^{96+128b}.
$$
所有 $l$ 及 $0\le d\le D_2$ 的分数之和至多 $(D_2+1)(L_*+1)h_b2^{22+L_*}<q^{20}$。因此有相邻的 $R=W(z),R^+=W(z+1)$，各精度的全部记录都没有变化。以下省略 $R$。在 $\Gamma_W$ 上取尺度 $e_W+3s$ 的正则集 $T_0$。有 $|R^+|\le2|W|$，且 $R+T_0,R+T_0-T_0\subseteq R^+$。

### 4.2 分段线性扣分

记 $K_l=2^{22+l}$。对适当的 $l$ 和 $Z=Z_l$，以及
$$
 S=2^{28+l+64b},\qquad V_0=2^{10+l},\qquad U_b=2^{64+\lambda+64b},
$$
我们要证明存在自然数 $d,e_1,v$，满足
$$
 10 Z(d)\ge K_l,\quad Z(d)=Z(e_1),\quad
 d+Sv\le e_1\le D_2,\quad v\ge V_0, \tag{9}
$$
以及对每个整数 $t\ge1$ 都有
$$
 \begin{gathered}
 e_1+1\le tvU_b\quad\text{或存在 }0\le r\le e_1\text{ 使}\\
 e_1+1\le r+tvU_b,\qquad Z(r)+16\cdot8192t\le Z(d).
 \end{gathered} \tag{10}
$$

先置
$$
 A_0=K_{L_*}/8,\qquad v=2^{23+64b-2\lambda},\quad
 w_l=2^{28+l+64b}v,\quad E_l=D_0+64 A_0(w_{L_*}-w_l).
$$
这里 $w_l=2w_{l-1}$ 当 $l>0$。由于 $A_0w_{L_*}=2^{74+128b}$，有 $E_l\le2^{81+128b}\le D_1$。初始损失 $16L_0^2+2\le E_{L_*}$，且 $(9/8)^{32}\ge2^5,\ Pb\le K_{L_*}/32$。故用 $j=b,f=\mu_{A'}$ 和第 3 节的初始集合得 $Z_{L_*}(E_{L_*})\ge A_0$。

从 $l=L_*$ 逐步向下，每次进入时都有 $Z_l(E_l)\ge A_0$。当 $l>0$ 且 $Z_l(E_{l-1})\ge4A_0$ 时，取达到该分数的见证。因 $K_{l-1}=K_l/2$ 且 $Pj\le A_0$，开平方后得 $Z_{l-1}(E_{l-1})\ge A_0$，可以进入下一步。若到达 $l=0$，使用 4.3 节。否则有
$$
 E=E_l,\qquad D=E_{l-1}=E+32 A_0 w_l,\qquad Z(E)\ge A_0,\quad Z(D)<4 A_0.
$$
令
$$
 R_0=2^{64+128b-\lambda},\qquad T=2^{9+L_*-l},\qquad C(x)=x+T\max(0,x-E).
$$
这些参数满足
$$
 4T w_l=R_0,\quad 8E\le R_0 A_0,\quad v U_b\ge 262144 R_0,\qquad v\ge V_0 . \tag{8}
$$

取使 $R_0 Z(d)-C(d)$ 最大的 $0\le d\le D$。与 $E$ 比较得 $8Z(d)\ge 7A_0$，从而 $10 Z(d)\ge K_l$。同时
$$
 T\max(0,d-E)\le C(d)\le R_0 Z(d)\le 4R_0 A_0 .
$$
因此 $d\le E+16 A_0 w_l$。取 $e_1=d+w_l\le D$。因 $C(e_1)-C(d)\le(T+1)w_l<R_0$，最大性和分数的整数性给出 $Z(e_1)=Z(d)$，得到 (9)。

若 $e_1+1>tvU_b$，令 $r=e_1+1-tvU_b$。由 (8) 有 $r\le d$，并且
$$
 R_0 (Z(d)-Z(r))\ge C(d)-C(r)\ge d-r
 =tvU_b-w_l-1\ge16\cdot8192t R_0 .
$$
这就得到 (10)。前一段斜率小，可以保住初始分数。后一段斜率大，可以在短区间内找到足够长的稳定段。

### 4.3 最粗刻度

到达 $l=0$ 时，$Z_0(D_1)\ge Z_0(E_0)\ge A_0$。置 $Z=Z_0,\ E=D_1,\ D=D_2,\ k=23+64b$，这一节把 $A_0$ 重新取为 $2^{10+\lambda}$，仅作宽度常数。由 (7) 及参数可知
$$
 Z(D)<2^k,\quad 4E\le D,\quad 4\cdot 2^k S V_0\le D,\quad
 4(k+1)\le A_0,\quad 128\cdot8192 A_0 S\le U_b .
$$

对 $0\le i\le n_0=2^k$，取首次使记录至少为 $i$ 的位置
$$
 p_i=\min(\{d\le D: Z(d)\ge i\}\cup\{D+1\}).
$$
于是 $p_0=0,\ p_{n_0}=D+1$。对 $i<n_0$ 置
$$
 w_i=p_{i+1}-p_i,\qquad
 B_i=\sum_{r=0}^k\frac{p_i-p_{\max(0,i-2^r)}}{2^r}.
$$
每个尺度中每个 $w_i$ 被计入至多 $2^r$ 次，故 $\sum B_i\le(k+1)(D+1)$。取覆盖回看长度的最小二的幂，得 $p_i-p_j\le 2(i-j)B_i$ 对每个 $0\le j\le i$ 都成立。

选 $p_{i+1}>E$、$w_i>SV_0$ 且 $B_i\le A_0 w_i$ 的 $i$。若不能同时满足，则从 $E$ 到 $D+1$ 的总长度至多为
$$
 n_0 SV_0+(k+1)(D+1)/A_0<D+1-E
$$
，末步用上面四个参数不等式，矛盾。取 $d=p_i,e_1=p_{i+1}-1,v=\lfloor(w_i-1)/S\rfloor$，则 $Z(d)=Z(e_1)=i\ge Z(E)$，故 (9) 成立且 $w_i\le2Sv$。令 $j'=\max(0,i-16\cdot8192t)$，有
$$
 e_1+2-p_{j'}\le (1+32\cdot8192t A_0)w_i+1\le tvU_b.
$$
若 $p_{j'}=0$，用 (10) 第一种情况。否则取 $r=p_{j'}-1$，由 $Z(r)<j'$ 得第二种情况。

### 4.4 选取参照集合

令 $i=Z(d),\ K=K_l$。固定实现分数 $i$ 的 $j,f,X$。记 $h=h_j,\ M_*=M_f(X)$。由 $10i\ge K$ 及 $(17/16)^{10}<2$，有 $M_*\ge17/16$。此后把 $v$ 乘以 $h_b/h$，把 $S,U_b$ 乘以 $h/h_b$，仍然使用字母 $v,S$，把新的 $U_b$ 记为 $U$。于是

$$
 S=64hK,\qquad U=2^{64+\lambda+64j}.
$$
式 (9)、(10) 的乘积不变，$v$ 仍为整数。由 (7)，对 $H\subseteq R^+$，只要损失至多 $r\le D$，就有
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

## 6. 分层计数和平移

还需限制低概率误判的总数。对每个整数 $t\ge1$，记 $H_t=\{x\in R^+:P(x)\ge2^{-tv}\}$。断言
$$
 |H_t|\le2^{tvU}|Y|. \tag{15}
$$
若 (10) 的第一种情况成立，则 $|R^+|\le2|W|\le2^{c+1}|Y|$ 已经足够。否则取 (10) 给出的 $r$。由 $\theta^{2^{10+l}}\ge1/2$ 得 $\theta^K\ge2^{-4096}$，故 $M_*^K\le2^{8192}(\theta a)^K$。若 (15) 不成立，则
$$
 T=\mathbb E_{H_t,Y}F(x-y)^{Kv}
 \ge 2^{-tv}(\theta a)^{Kv}\ge 2^{-(t+8192)v} M_*^{Kv}\ge1 .
$$
末步用了 $M_*^K\ge2^i$ 和 $i\ge16\cdot8192t$。由 (6) 得 $H'\subseteq H_t,Y'\subseteq Y$，交叉均值记为 $b'$。有 $M_*^K\le 2^{t+8193}(b')^K$。由于 $|H_t|>2^{tvU}|Y|$ 和 $c+hKv+2\le e_1\le r+tvU$，$H'$ 的损失至多 $r$，$Y'$ 的损失至多 $e_1$。所以
$$
 2^{2(i+Pj)}\le M_*^{2K}
 \le2^{2(t+8193)}(M_f(H')M_f(Y'))^K
 <2^{2(t+8193)+Z(r)+1+i+1+2Pj}.
$$
这与 $Z(r)+16\cdot8192t\le i$ 矛盾，故 (15) 成立。

独立均匀地从 $Y$ 取 $m=16U=2^{68+\lambda+64j}$ 个样本，至少一半检查通过时接受该行。由 (13) 及 Markov 不等式，$Y$ 上被拒绝的点数期望至多 $2\cdot 2^{-2v}|Y|\le\epsilon|Y|/4$。对 $2^{-(t+1)v}<P(x)\le2^{-tv}$ 的行，接受概率至多 $2^mP(x)^{m/2}\le2^{-4tvU}$，因为 $v\ge4$。误判风险行中 $P(x)\le2^{-v}$ 而被接受的点数期望至多
$$
 \sum_{t\ge1}|H_{t+1}|2^{-4tvU}
 \le |Y|\sum_{t\ge1}2^{-(3t-1)vU}\le2^{-vU}|Y|\le\epsilon|Y|/4.
$$
概率零的点不贡献。Lean 以剩余概率层数作有限归纳。由 Markov 不等式，至少一半样本元组同时使两种错误各至多 $\epsilon|Y|$。

把每个合格元组所有坐标同时加上同一个 $z\in T_0$。这些像都在 $(R^+)^m$ 中，且固定 $z$ 时平移为单射。故有一个公共像和非空的平移集合 $Z\subseteq T_0$，满足
$$
 |T_0|\le2^H|Z|,\qquad H=1+(D_2+1)m. \tag{16}
$$
事实上公共像的重数至少为 $|T_0||Y|^m/(2|R^+|^m)$。取 $z_0\in Z$。若 $x\in Y$ 被 $z$ 对应的元组接受，则 $x+z-z_0\in R^+$ 被 $z_0$ 对应的元组接受。除去被第一个元组拒绝的点、第二个元组接受的低概率风险行和全部高概率风险行，损失至多 $3\epsilon |Y|$。因此
$$
 \mathbb E_{z\in Z,x\in Y,y\in X} F(x-y+z-z_0)
 \ge(1-3\epsilon)(1-2\epsilon)a\ge(1-7\epsilon)M_*. \tag{17}
$$

## 7. 传递、增密和终止

设 $b_k=w_f(k)|\widehat{\mu_X}(k)\widehat{\mu_Y}(k)|$，$\Delta=\{k:|\widehat{\mu_Z}(k)|\ge1/2\}$。由 第 4.4 节的上界，$\sum b_k\le(1+\epsilon)M_*$。对 (17) 作傅里叶展开并取绝对值得
$$
 2(1-7\epsilon)M_*\le2\sum_k b_k|\widehat{\mu_Z}(k)|
 \le\sum_k b_k+\sum_{k\in\Delta} b_k.
$$
所以 $\sum_{\Delta} b_k\ge(1-15\epsilon)M_*$。此处固定的 $1/2$ 能成立，正是因为 第 4.4 节的上界 和 (17) 右端的比值接近一。

由 (4)、(16)，可以在尺度 $e_W+8s$ 取得正则集 $D$，至多追加 $32(H+3)$ 个频率，使得对所有 $k\in\Delta$ 有 $|\widehat{\mu_D}(k)|^2\ge1-2\epsilon$。取
$$
 f'(x)=\mathbb E_{z\in D}\mu_{A'}(x+z).
$$
于是 $w_{f'}(k)=w_{\mu_{A'}}(k)|\widehat{\mu_D}(k)|^2$。对 $\Delta$ 上每项用 $2uv\le u^2+v^2$，得
$$
 \max(M_{f'}(X),M_{f'}(Y))
 \ge (1-2\epsilon)(1-15\epsilon)M_*
 \ge (1-17\epsilon)M_* .
$$
第一步还用到了 $w_f\le w_{\mu_{A'}}$。两集合均在 $R$ 内且损失至多 $e_1$。

若 $j>0$，令 $g=h_{j-1}$。假定 $\beta\|f'\|_\infty\le 2^g$。由 $(1-17\epsilon)^{2^{4+l}}\ge1/2$ 得 $(1-17\epsilon)^K\ge2^{-2^{18}}$。因此上式中能量较大的集合与 $f'$ 可在 $j-1$ 层取得至少
$$
 i+Pj-2^{18}-P(j-1)\ge i+1
$$
的分数，与 $Z(e_1)=i$ 矛盾。故峰值超过 $2^g$。若 $j=0$，则 $\beta\|f'\|_\infty$ 至少为 $(1-17\epsilon)M_*\ge133/128$，取 $g=1$。选择 $D$ 的相应平移，取与 $A'$ 的交集再移回，仍无三项等差数列。其相对密度为 $\alpha_1=\alpha'\beta\|f'\|_\infty$，因 $\alpha'\ge(1-\eta)\alpha$ 有
$$
 2^g\alpha^{65536}\le \alpha_1^{65536}.
$$
第 3 节直接增密时取 $g=1$，也满足此式。故每次 $g\ge1$ 且 $\sum g\le65536 L_0$，迭代必停止。

令 $g=2^{64\max(0,j-1)}$。由各参数
$$
 H+3\le 2^{168+\lambda+128b+64j},\qquad
 32(H+3)\le 2^{288+\lambda+128b}g.
$$
因此临时的新增秩小于 $q^{20}$，正式保留的总秩连同初始频率至多 $1+2^{288+\lambda+128b}\,65536 L_0\le q^{20}$。这验证了各处所需的正则化和大谱引理条件。每次尺度增加至多 $14s$，所以终止时
$$
 6(e+2s+2)\le 2^{40+\lambda+64b}.
$$
对停止时的 $B'$ 用 (3) 和 $|B'|<2^{2L_0+4}$，得
$$
 \log M\le 2^{352+2\lambda+256b}. \tag{18}
$$

## 8. 整数形式和 Lean 文件

令 $P(x)=2^{354}(2^{512})^4(\ell(x)+8)^2x^4+1$。在 [Cluster.Main](../../formal/PathWeaverFormal/Roth/Cluster/Main.lean) 中证明了

* `three_free` 给出 $\ell(M)\le P(\ell(M)+5-\ell(|E|))$。
* `lower` 给出 $\ell(N)\le P(\ell(h(N))+5)$，适用于所有 $N\ge1$。

两个参数 $x$ 均满足 $12M\le2^x |E|$，后一个使用第 1 节的最大色类或最大三项等差数列自由集。取 $b=\max(8,\lfloor\ell(x)/64\rfloor+1)$，有 $x\le L_0\le2^{512}x$，$2^\lambda\le2b\le2(\ell(x)+8)$。代入 (18) 并用 $N\le 2M$ 即得。实数渐近式 (1)、(2) 是这两个整数结论的纸笔推论。两次 `#print axioms` 均仅列出 `propext`、`Classical.choice`、`Quot.sound`。

以下路径相对于 [formal/PathWeaverFormal/Roth](../../formal/PathWeaverFormal/Roth/)。

| 步骤 | 主要模块 |
|---|---|
| 正则化和局部大谱 | `Ball`、`Regular`、`Riesz`、`Chang`、`Restart/Extend` |
| 初始高矩和一般筛选 | `HighMoment`、`Restart/Source`、`Restart/Sift` |
| 记录的宽度 | `Restart/Record`、`Cluster/Width`、`Cluster/Select`、`Cluster/Joint`、`Cluster/Tangent`、`Cluster/Ramp`、`Cluster/Resolution` |
| 中心化张量矩 | `Cluster/Tensor`、`Extract`、`Center`、`Stable`、`Deviation`、`Tilt`、`Profile` |
| 分层与抽样平移 | `Cluster/Rows`、`Samples`、`Bands`、`Errors`、`Shifts` |
| 频率阈值和单轮输出 | `Restart/Transmit`、`Cluster/Half`、`Cluster/Send` |
| 参数、扣分和迭代 | `Cluster/Costs`、`Rounds`、`Volume`、`Restart/Stage`、`Restart/Iteration` |
| 区间归约 | `Restart/Main`、`Cluster/Main` |
