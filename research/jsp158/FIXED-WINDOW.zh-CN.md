# 对称差消去与同一窗口上的矩下界

2026-12-20 · Erdős 第 160 号问题 · 纸笔推导，待独立审阅

## 1. 结论

沿用[加权零和子列](WEIGHTED-BRIDGE.zh-CN.md)的记号。给定 $0<\theta<1/2$。设 $E\subset[0,M)\cap\mathbb Z$ 非空，无非平凡三项等差数列，
$L=\lceil\log_2(12M/|E|)\rceil,\ p=16L,\ 0\le J\le\lfloor\log_2 L\rfloor$，$J$ 为整数。下列两项至少成立一项。

* $\log_2 M\ll_\theta 2^J L^3\log_2(2L)$。
* 在下述增密过程中有一步，存在**同一个**正则 Bohr 集 $D$，使该步的中心化自相关 $g$ 满足
$$
 \left(\mathbb E_{x,y\in D}|g(x-y)|^{2^jp}\right)^{1/(2^jp)}
 \ge \tfrac18 2^{\theta j}\qquad(0\le j\le J). \tag{1}
$$
该步从当前频率表统一取一次二分之一，秩不增加，尺度只增加 $O_\theta(\log(2L))$。$D$ 的秩为 $O_\theta(2^J L^2)$。

(1) 是各阶矩的绝对下界，不断言相邻实空间矩的比值。原[二择一结论](WEIGHTED-BRIDGE.zh-CN.md)允许每次变换窗口，第一项还乘有 $J+1$。这里把倍增移到频率集合上。两条结论都没有排除大矩情形。

## 2. 同时消去两个方向

在有限阿贝尔群的频率群上取对称非负权 $w$。记
$$
 A_m(S)=\sum_{k_1+\cdots+k_m\in S}\prod_i w(k_i),\qquad A_0(S)=1\quad(0\in S).
$$
$uS$ 为 $u$ 重和集，$\operatorname{Span}(Y)$ 为表 $Y$ 中元素的带符号和，系数属于 $\{-1,0,1\}$。以下 $S=-S,\ 0\in S$。

**引理。** 存在仅依赖 $\theta$ 的整数 $r_0$ 和常数 $\delta>0$。若 $r\ge r_0,\ n=2r,\ a>0$ 且
$$
 A_r(S)\ge a^r,\qquad A_m(2S)\le (2^\theta a)^m\quad (1\le m\le n),
$$
则有长度至多 $n$ 的表 $Y$ 满足
$$
 w(2S+\operatorname{Span}(Y))\ge\delta a . \tag{2}
$$
这里 $w(U)$ 表示集合内的权重和。$r$ 无须为偶数。

**证明。** 取 $\lambda=(1/2+1-\theta)/2$，则 $1/2<\lambda<1-\theta$。选 $0<\eta<1/2$ 使二元熵 $H_2(\eta)<2\lambda-1$，再取 $\delta=2^{-4/\eta}$。称 $n$ 元组的一个 $r$ 元位置集合格，若其自身和补集的频率和都在 $S$ 中。记合格数为 $q$，$C=\binom nr$。对元组按乘积权计数，$q$ 的加权总和至少为 $Ca^n$。有合格集的元组总和在 $2S$ 内，故 $0<q<2^{\lambda n}$ 的贡献至多 $2^{(\lambda+\theta)n}a^n$。由 $C\ge 2^n/(n+1)$，充分大的 $r_0$ 保证这至多是 $Ca^n/2$。因 $q\le C$，故 $q\ge2^{\lambda n}$ 的元组总权至少 $a^n/2$。

对这种元组取极大位置集 $I$，使其任何非平凡带符号和都不落在 $2S$。合格集在 $I$ 外的取值决定其在 $I$ 内的取值，否则两和之差给出一个禁止关系。因此 $|I|\le(1-\lambda)n$。极大性保证每个 $j\notin I$ 满足 $k_j\in2S+\operatorname{Span}((k_i)_{i\in I})$。

至少 $2^{(2\lambda-1)n}$ 个合格集在 $I$ 上取值相同。其中有 $A,B$ 满足 $|A\triangle B|\ge\eta n$。否则以其中一个为球心，汉明球内点数至多 $\sum_{j\le\eta n}\binom nj\le2^{H_2(\eta)n}$，最后一步将 $(1+z)^n$ 取 $z=\eta/(1-\eta)$ 即得。

令 $U=A\triangle B$。从 $A$ 的和减去 $B^c$ 的和，得
$$
 \sum_{i\in A\cap B} k_i-\sum_{i\notin A\cup B} k_i\in2S. \tag{3}
$$
因此可以一次删去整个 $U$。剩余位置包含 $I$，系数只有正负一。对固定的删除位置和剩余符号，将负号处的频率取反，乘积权不变。若 (2) 不成立，则每个被删位置填回时，可用频率总权小于 $\delta a$，因为可用整个剩余表代替 $I$。不需要知道 $I$ 是哪一个子集。故此种模式下的总权至多
$$
 A_{n-|U|}(2S)(\delta a)^{|U|}
 \le 2^{\theta n-4n}a^n .
$$
每个位置状态为删、正、负之一。乘 $3^n$ 后小于 $a^n/2$，矛盾。证毕。

与[前稿第 2 节](WEIGHTED-BRIDGE.zh-CN.md)的区别是 (3) 用了补集，消除了所有系数二。证明思路的外部背景见 [Leng 和 Milićević，第 2 节](https://arxiv.org/pdf/2612.23392)。这里不主张优先权。

## 3. 对短元组补齐长度

给定含零的对称集 $\Lambda$，令 $B_*=4r_0$，$S_j=B_*^j\Lambda$，$R_j=2^jp$，并设 $p\ge2r_0$。定义
$$
 b_j=\max_{r_0\le m\le R_j} A_m(S_j)^{1/m}.
$$
若 $b_0\ge1/4$，则或者对某个 $j<J$ 能用长至多 $R_{j+1}$ 的表在 $2S_j+\operatorname{Span}(Y)$ 内取得至少 $\delta/4$ 的权重，或者 $b_j\ge 2^{\theta j}/4$ 对所有 $j\le J$ 成立。

事实上，取第一次 $b_{j+1}\le2^\theta b_j$，并取实现 $b_j$ 的 $r$。对 $r_0\le m\le2r$，由 $2S_j\subset S_{j+1}$ 已有引理所需上界。对 $1\le m<r_0$，令 $u=\lceil r_0/m\rceil$。把 $u$ 个元组顺序连接，得
$$
 A_m(2S_j)^u\le A_{um}(2uS_j)\le b_{j+1}^{um},
$$
因为 $r_0\le um<2r_0$，$2u\le B_*$。这补齐了所有短阶，故引理适用。若没有这一步下降，逐次相乘即可。

## 4. 把所有谱和放到同一个窗口

沿用[前稿第 3、4.1 节](WEIGHTED-BRIDGE.zh-CN.md)的归一化和初始步骤。为避免常数互相依赖，先固定 $\theta,r_0,\delta$，再取
$\xi=\min(2^{-600},\delta/1000)$，
$s=C_\theta\lceil\log_2(2L)\rceil$，其中整数 $C_\theta$ 足够大，使
$$
 2^s\ge 10^6\xi^{-1}(2L)^{20+\lceil\log_2 B_*\rceil}.
$$
秩不超过 $L^{10}$ 时，前稿体积倍增和逐步正则化证明仍适用。尺度 $e$ 指半径在 $[2^{-e-1},2^{-e}]$ 内，扩大 $2^{-e-s}$ 时体积至多乘 $1+\xi$。群阶取严格大于 $2M$ 的最小三的幂。

具体地，当前集合 $A_0$ 包含在表 $\Gamma_0$、尺度 $e_0$ 的正则集 $B_0$ 内，密度 $\alpha\ge2^{1-L}$。取同表尺度 $e_0+2s,e_0+4s$ 的 $B,B_1$。若 $|B|<2^{2L+4}$ 则停止。若能直接增密至 $(1+\xi)\alpha$ 则继续。否则由前稿第 4.1 节在同一平移取得 $A\subseteq B,A_1\subseteq B_1$，密度都至少 $(1-3\xi)\alpha$。写 $\beta=|B|/|G|$，
$$
 f=\mu_A-\mu_{B^+},\quad g=\beta(f\circ f),\quad w(k)=\beta|\widehat f(k)|^2 .
$$
其中 $\mu_X=|G|1_X/|X|$，$B^+$ 为上述扩大集。前稿第 4.1 节由无三项数列和张量柯西不等式给出
$M_p(W)\ge1/2$，其中 $W$ 使用表 $2^{-1}\Gamma_0$、尺度 $e=e_0+6s$，$M_p$ 如 (1) 左端。减小 $\xi$ 只加强其中的体积估计。

取同表尺度 $e+3s,e+6s$ 的正则集 $V,D$。令 $\Lambda=\{k:|\widehat{\mu_V}(k)|\ge1/2\}$。以下先确认 $b_0\ge1/4$。记 $U$ 为 $W$ 扩大 $2^{-e-s-1}$ 后的集合，$t=p(L+4)$，取概率密度 $\nu=\mu_U*\mu_V^{*t}$。有 $W-tV\subseteq U$，故 $\nu\ge\mu_W/(1+\xi)$。偶次矩满足
$$
 \mathbb E_{X,Y\sim\nu}g(X-Y)^p
 =\sum_{k_1,\ldots,k_p}\prod_i w(k_i)\left|\widehat\nu\left(\sum_i k_i\right)\right|^2
 \ge 2^{-p}(1+\xi)^{-2},
$$
其中 $X,Y$ 独立。由 Parseval 及 $|A|/|B|\ge2^{-L}$，
$\sum w=\beta\|f\|_2^2\le2^L$，所以频率和在 $\Lambda$ 外的贡献至多 $2^{-2t+Lp}$。其余傅里叶因子至多一，故 $A_p(\Lambda)\ge4^{-p}$。这里加长初始卷积，避免了对下一窗口矩的任何先验上界。

对 $z\in D,\ k\in\Lambda$，用 $V+z\subseteq V^+$ 比较字符均值，得到 $|\chi_k(z)-1|\le4\xi$。要同时控制 $B_*^J$ 项，需更小误差。具体做法是在选取 $V$ 时单独要求扩大 $2^{-e-4s}$ 后体积增长至多 $1+\xi/(16B_*^J)$。这个要求可行，因为半径区间可走 $2^{s-1}$ 步，若步步失败，总增长将超过 $2^{6|\Gamma_0|}$。此要求也蕴含原正则性。于是 $|\chi_k(z)-1|\le\xi/(4B_*^J)$，且对 $k\in2S_J$ 有 $|\widehat{\mu_D}(k)|^2\ge1/2$。同样的点态估计对同表同尺度再加任意频率的窗口也成立。

若第 3 节第二项成立，取实现 $b_j$ 的 $m$，用上面的傅里叶展开（允许 $m$ 为奇数），得
$$
 M_{R_j}(D)^m\ge\mathbb E_{x,y\in D}g(x-y)^m
 \ge A_m(S_j)/2=b_j^m/2.
$$
由此得到 (1)。

## 5. 增密与迭代

若第 3 节第一项成立，则将表 $Y$ 加入 $2^{-1}\Gamma_0$，取尺度 $e+6s$ 的正则集 $D'$。带符号和的附加相位误差至多 $R_J2^{-e-6s}$，故在 (2) 的集合上 $|\widehat{\mu_{D'}}|^2\ge1/2$。于是
$\beta\|f*\mu_{D'}\|_2^2\ge\delta/8$。因 $B+D'-D'\subseteq B^+$，展开平方，与[前稿第 4.2 节](WEIGHTED-BRIDGE.zh-CN.md)相同，得到
$$
 \beta\|\mu_A*\mu_{D'}\|_\infty
 \ge (1+\xi)^{-1}+\delta/8 .
$$
乘 $(1-3\xi)\alpha$ 即超过 $(1+\xi)\alpha$。平移取交后继续。

初始表为 $\{0\}$，尺度零。至多 $O_\theta(L)$ 次增密，秩每次增加至多 $2^jp$ 的两倍且不超过 $2^Jp$，尺度每次增加至多 $12s$，与 $J$ 无关。对充分大的 $L$，秩始终小于 $L^{10}$。若停止于小体积，则对最终的 $B$ 用体积下界 $\log_2(|G|/|B|)\le6|\Gamma_0|(e_0+2s+2)$，得到第 1 节第一项。有限个小 $L$ 由[已有整数界](ROTH-REFINE.zh-CN.md)并入常数。

取 $J=\lfloor\gamma\log_2 L\rfloor,\ 0<\gamma<1$。若能在所有上述步骤排除 (1)，可推出 $\log M\ll_{\theta,\gamma}L^{3+\gamma}\log(2L)$。目前缺少这种排除论证。单独使用 $|g|\le2^L$ 远远不够。
