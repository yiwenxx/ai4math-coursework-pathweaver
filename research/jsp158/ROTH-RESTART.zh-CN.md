# 保留交叉能量的迭代平滑

研究手稿 · 2026-12-20 · 待独立审阅

[后续的谱矩倍增](ROTH-POWER.zh-CN.md)把下界提高至 $\log h(N)\ge(\log N)^{1/5}\exp(c\sqrt{\log\log N})$。下面先给出不需要倍增步骤的证明。Lean 当前实现的外部增密在小峰值处切换到倍增步骤，再从加强式推出本文原有的两个整数结论。

## 1. 目标和所用引理

本文和[能量极值篇](ROTH-ENVELOPE.zh-CN.md)组成一份证明。沿用该篇第 2 至 4 节的定义和证明，下文重新推导第 5 节起的增密步骤。所有对数以 $2$ 为底。已在本地 Lean 中验证的整数不等式蕴含

$$
 \log M\ll (\log(12M/|E|))^5 (1+\log\log(12M/|E|))
 \tag{1}
$$

其中 $E\subseteq[0,M)$ 非空且无非平凡三项等差数列。它蕴含

$$
 h(N)\ge 2^{c(\log N/\log\log N)^{1/5}}
$$

对充分大的 $N$ 成立。这个推论使用前篇第 1 节的三项等差数列自由集归约，所以它不能用来区分四项着色的整体约束和单色类约束。本文不作首创性声明。

前篇用谱的总权重决定是否增密。这里在选出一个谱 $\Delta$ 后，还保留两个测试集合 $X,Y$ 的傅里叶系数。如果平滑后没有足够大的峰值，同一对测试集合中至少一个会为下一轮提供足够大的起始能量，而且下一轮可以使用更小的峰值上界。各轮从相同的原集合重新平滑，因而一次增密只支付最后一轮的新增秩。

## 2. 非均匀分布和筛选

以 $B'$、$A'\subseteq B'$ 表示前篇第 3 节的第一对局部集合，$\beta=|B'|/n$，$\alpha'=|A'|/|B'|$。沿用均匀概率归一化，令 $f$ 为群上的非负有理值概率密度，$\mathbb E f=1$。使用

$$
 F_f(t)=\beta(f\circ f)(t),\qquad w_f(k)=\beta|\widehat f(k)|^2,\qquad
 \mathcal E_f(X)=\mathbb E_{x,y\in X} F_f(x-y)=\sum_k w_f(k)|\widehat{\mu_X}(k)|^2 .
$$

若 $\beta\|f\|_\infty\le 2^h$，则 $F_f\le2^h$，每个能量也至多 $2^h$。$f$ 取 $\mu_{A'}$ 或 $f(t)=\mathbb E_{c\in C}\mu_{A'}(t+c)$。无论 $C$ 是什么，都有 $w_f\le w_{\mu_{A'}}$。后面的筛选不要求 $f$ 支撑在 $B'$ 上。

说明前篇第 4 节如何用于 $F_f$。取整数 $m(x)\ge0$、$U=\sum m(x)>0$、$K=\max m$ 使 $f(x)=n m(x)/U$。每次检查是三元组 $(s,i,j)$，其中 $s\in G$ 和 $0\le i,j<K$ 独立均匀。左侧 $x$ 通过的条件是 $i<m(s+x)$，右侧 $y$ 通过的条件是 $j<m(s+y)$。单点通过的检查数恰为 $KU$。共同通过的检查数为 $\sum_s m(s+x)m(s+y)=U^2F_f(x-y)/|B'|$。因此可在前篇第 4.1 节取 $a=KU$、$b=K^2|B'|$，此时 $b/a=\beta\|f\|_\infty\le2^h$。

记 $\tau^v=\mathbb E_{X,Y} F_f(x-y)^v\ge1$。筛选后两侧大小损失的对数各至多 $vh+2$。均值目标仍给出 $\sqrt{\mathcal E_f(X')\mathcal E_f(Y')}\ge 2^{-1/v}\tau$。给定整数 $c\ge1$，频率目标给出 $F_f(x-y)<2^{-c/v}\tau$ 的点对比例至多 $2^{1-c}$。这是因为这些点对在按 $F_f^v$ 加权时总质量至多 $2^{-c}$，删去不合格检查后分母至少保留一半。

## 3. 轮次和预算

取整数 $B_0\ge8$，$b=4B_0$，$q=2^{8b}=2^{32B_0}$，$L=q^2$。一轮外部增密内，从 $j=B_0$ 开始依次递减至零。每个 $j$ 使用下列参数

$$
 p=2^j,\quad r=p^{32},\quad h=r^2,\quad w=q^2/r,\quad
 a=w/p^3,\quad v=2^{12}p^2w,\quad k=64v,\quad c=32+2j,\quad
 \eta_j=1/(1024p).
$$

这些比值 $w,a$ 都是二的整数幂，$a\ge2^{29B_0}$。取 $C_0=2^{40}$，记

$$
 D_j=C_0(3q^4+q^4/p-h^2),\qquad
 T_j=9/8-1/(32p).
$$

进入轮次时，除第 2 节的峰值条件外，假设已有某个 $X_0$，满足 $\mathcal E_f(X_0)\ge T_j$ 及 $|X_0|\ge 2^{-D_j}|W|$。$W$ 为前篇第 3 节的正则集，$X_0$ 位于下面指定的扩张内。第一轮取 $f=\mu_{A'}$，$h=q^2$。前篇第 3 节和第 5 节开头的初次筛选给出 $X_0\subseteq W$，能量至少 $2^{1/4}>9/8$，损失至多 $16q^4+2\le D_{B_0}$。若 $j>0$，下一轮允许的额外大小损失至少为 $2^{39}(q^4/p+h^2)$，允许的能量下降为 $1/(32p)$。

### 3.1 扩张和记录

取前篇第 5 节的 $W(z)$，允许 $0\le z\le q^{20}$。取同一频率表、尺度 $e_W+3s$ 的正则集 $T$。对每个整数 $0\le d\le 2^{44}q^4$，置

$$
 z(d,R)=\max\big(\{0\}\cup\{t\in\mathbb N:\exists X\subseteq R,\ |X|\ge2^{-d}|W|,
 \quad 2^t\le\mathcal E_f(X)^k\}\big).
$$

每个记录不超过 $kh$。对所有 $d$ 的记录求和，所得上界 $(2^{44}q^4+1)kh<q^{12}$。从上轮停下处开始沿扩张链向前走，因记录对空间单调，不到 $q^{12}$ 步就有相邻的 $R=W(z),R^+=W(z+1)$ 满足所有记录相同。所有轮次合计至多 $(B_0+1)q^{12}\le q^{20}$ 步，仍在 $W^{1/2}$ 内。因而 $|R^+|\le2|W|$，$R+T-T\subseteq R^+$，$R+T\subseteq R^+$。初始集合 $X_0$ 在当前 $R$ 内。以下将 $z(d,R)$ 记成 $z(d)$。

## 4. 构造两种大小网格

目标是在损失 $D_j+2^{39}(q^4/p+h^2)$ 以内，找到 $X,Y\subseteq R$、$M_*>0$ 及 $\sigma\in\{v,1\}$。写 $\lambda=2^{-c/\sigma}$、$S=\{t:F_f(t)\ge\lambda M_*\}$ 和

$$
 P(x)=\Pr_{y\in Y}[x-y\in S],\qquad H_t=\{x\in R^+:P(x)\ge 2^{-t}\},\qquad
 U_*=2^{96}p^{10}w h .
$$

所需性质为
$$
 \mathcal E_f(X),\mathcal E_f(Y)\le2M_*,
 \quad\Pr_{X,Y}[x-y\notin S]\le2^{1-c},
 \quad |H_t|\le2^{tU_*}|X|\quad(t\ge1).
 \tag{2}
$$

### 4.1 第一张网格

取 $S_0=\lfloor D_j/a\rfloor+1$，$S_1=1024vh$，令 $d_i$ 从 $d_0=0$ 起前 $a$ 步步长 $S_0$，后 $9a$ 步步长 $S_1$。由 $awh=q^4/p^3$ 得

$$
 S_1\le S_0\le 2^{43}p^3wh,\quad
 D_j\le d_a\le D_j+a,\quad d_{10a}\le D_j+2^{28}q^4/p .
$$

记 $z_i=z(d_i)$。对数列 $64a+\max(0,z_i+16a-z_a)$ 用前篇第 5.1 节的整数数列引理，参数取 $a$，两个步长阈值都取 $1$。在 $i=a$ 时值为 $80a$，而 $2\log a\le a$。若返回高值，则有某 $i\le10a$ 满足 $z_i\ge64a^2$，这里用 $z_a\ge16a$，它由 $T_j\ge35/32$ 和 $k=2^{18}p^5a$ 得到。此时转入第 4.2 节。否则有 $i<10a$ 满足

$$
 z_i+8a\ge z_a,\quad z_{i+1}<z_i+k,\qquad
 2z_i\ge z_{i+1}+z_s+64(2pt+102)\quad
 (t\ge1,\ s=i+1-65536pt\ge0).
 \tag{3}
$$

实际得到的正向增量小于 $64a\le k$。减去平移项时，$i$ 和 $i+1$ 处未发生截断，$s$ 处若发生截断只会加强不等式。

取实现 $z_i$ 的集合，能量记为 $M_*$。它满足
$$
 M_*\ge T_j 2^{-(8a+1)/k}\ge (1-\eta_j)T_j,\qquad \lambda=2^{-c/v}\ge1-\eta_j.
 \tag{4}
$$
第二个不等式用 $v\ge1024pc$，第一个用 $k\ge1024p(8a+1)$，以及 $(1+1/(1024p))^{1024p}\ge2$。以下取 $\sigma=v$。

### 4.2 第二张网格

假设有 $z_i\ge64a^2$。以 $S_2=1024h$ 为步长，令 $y_l=z(lS_2)$。取 $l_0=\lfloor d_i/S_2\rfloor+1\le 2^{44}w^2$，则 $y_{l_0}\ge64a^2$。取最早的 $l$ 使
$$
 y_l\ge 32a^2+\frac{l}{2^{45}p^6}.
$$
这样的 $l\le l_0$ 存在，因为 $w^2=p^6a^2$。只要 $y_{l+1}\ge y_l+k$ 就继续走一步，至多走 $h$ 步，因为记录不超过 $kh$。最后有
$$
 y_l\ge32a^2,\qquad y_{l+1}<y_l+k,\qquad
 2^{45}p^6(y_l-y_s)\ge l-s\quad(0\le s\le l).
$$
所有使用的损失都至多 $d_i+1024h(h+2)$。取 $\sigma=1$，令 $M_*$ 为实现 $y_l$ 的集合的能量。此时 $\log M_*\ge32a^2/k=w/(2^{13}p^8)$，远大于 $c+1$，故 $\lambda M_*\ge2$。

对每个 $t\ge1$，若 $s=l+1-2^{78}p^{10}wt\ge0$，由斜率界和 $k=2^{18}p^2w$ 得
$$
 2y_l\ge y_{l+1}+y_s+2k(t+c+1)+2.
 \tag{5}
$$
事实上 $2^{78}p^{10}wt-1\ge2^{45}p^6(k(2t+2c+3)+2)$。还有 $l+1\le2^{45}w^2$，从而 $t\le w/(2^{33}p^{10})$，故 $\log M_*\ge t+c$。

### 4.3 共用的筛选步骤

记选中的网格位置为 $i$，记录为 $z_i$，步长回退量为 $L_t=65536pt$ 或 $2^{78}p^{10}wt$。两张网格都有
$$
 z_{i+1}<z_i+k,\quad 2z_i\ge z_{i+1}+z_s+2(k/\sigma)(t+c+1)+2
 \quad (s=i+1-L_t\ge0).
 \tag{6}
$$
第一张网格用 $2pt+102\ge2(t+c+1)+1$。若 $s\ge0$，还有 $M_*^\sigma\ge2^{t+c}$。第一种情形由 $t\le10a/(65536p)$、$z_i\ge k/16$ 得到，第二种见上。

对实现记录的集合与自身应用频率目标，矩阶 $\sigma$，得 $X,Y$。两次筛选合计每侧最多损失 $2(\sigma h+2)$，小于任一步长。故两侧能量至多 $2M_*$，失败比例满足 (2)。对 $s<0$，$tU_*$ 至少覆盖从零到下一网格点的全部损失，故 $2^{tU_*}|X|\ge2|W|$。对 $s\ge0$，若 $|H_t|>2^{tU_*}|X|$，在 $H_t,Y$ 上有
$$
 \mathbb E F_f(x-y)^\sigma\ge 2^{-t-c}M_*^\sigma\ge1.
$$
用均值目标筛选，得到的 $X',Y'$ 满足 $\sqrt{\mathcal E_f(X')\mathcal E_f(Y')}\ge2^{-(t+c+1)/\sigma}M_*$。由于 $tU_*$ 至少覆盖从 $s$ 到 $i+1$ 的网格长度，$X'$ 在 $R^+$ 内满足 $s$ 的大小条件，$Y'$ 在 $R$ 内满足 $i+1$ 的大小条件。两处记录相同，故
$$
 2z_i\le z_s+1+z_{i+1}+1+2(k/\sigma)(t+c+1).
$$
若只使用整数非严格上界，取 (3)、(5) 中的富余量，把 (6) 的末项 $2$ 增加到 $3$ 即得矛盾。若使用记录上界的严格形式，末项 $2$ 已足够。至此得到 (2)。

## 5. 平移和谱的传递

把前篇第 6 节的误差参数换成 $\eta_j$，取样本数 $m=2^{24}p\,U_*$。第一项期望至多 $4\cdot 2^{1-c}|X|/\eta_j\le \eta_j|X|/4$。对 $2^{-t}\le P(x)<2^{1-t}$ 且 $P(x)\le1-\eta_j$ 的点，进入样本决定的集合的概率至多 $2^{-tm/(2^{16}p)}$。对 $t=1,2$ 沿用失败数的生成函数，$t\ge3$ 沿用枚举成功位置的方法。于是第二项期望至多 $|X|\sum_{t\ge1}2^{-255tU_*}<\eta_j|X|/4$。余下的平移计数完全相同，给出 $Z\subseteq T$ 和 $z_0\in Z$，满足
$$
 \frac{|T|}{|Z|}\le 2^H,\qquad H=1+(2^{44}q^4+1)m,\qquad
 \mathbb E_{Z,X,Y}F_f(x-y+z-z_0)\ge (1-3\eta_j)\lambda M_* .
$$

设 $d=2^{45}p^3$，$\Delta=\Delta_{1/d}(Z)$。由 (2)，所有频率上的 $\sum w_f|\widehat{\mu_X}\widehat{\mu_Y}|$ 至多 $2M_*$。又 $2/d\le\eta_j 2^{-c}\le\eta_j\lambda$，故
$$
 \sum_{\Delta} w_f|\widehat{\mu_X}\widehat{\mu_Y}|
 \ge (1-4\eta_j)\lambda M_* .
 \tag{7}
$$

对 $Z\subseteq T$ 用前篇第 2.2 节。可以令新增秩至多 $8d^2(H+3)$，并得正则集 $C$ 使
$$
 |1-\chi_\gamma(x)|\le\eta_j\quad(x\in C,\ \gamma\in\Delta).
$$
为说明精度，按前篇的证明选出频率表，取尺度 $e_T+5s$。若 $x\in C$，则 $2^i x$ 对表中各频率的偏差至多 $2^{-e_T-4s}$，对 $0\le i\le2j$ 都成立。前篇证明 (2) 的最后一步对这些点都适用，所以它们在 $\Delta$ 上的偏差至多 $1/1024$。对单位复数 $z$，若 $|1-z|\le1/1024$，则 $|1+z|\ge3/2$，所以 $|1-z|\le(2/3)|1-z^2|$。迭代 $2j$ 次后利用 $(2/3)^{2j}\le1/p$ 即得。

现在取 $f'(t)=\mathbb E_{x\in C}\mu_{A'}(t+x)$。在 $\Delta$ 上
$$
 w_{f'}= w_{\mu_{A'}}|\widehat{\mu_C}|^2
 \ge (1-\eta_j)^2 w_f .
$$
由 (7) 和 $u^2+v^2\ge2uv$ 知
$$
 \max(\mathcal E_{f'}(X),\mathcal E_{f'}(Y))
 \ge (1-\eta_j)^2(1-4\eta_j)\lambda M_*
 \ge T_j-1/(32p).
 \tag{8}
$$
最后一步在第一张网格用 (4) 及 $8\eta_j T_j\le1/(32p)$，在第二张网格用 $\lambda M_*\ge2$。选出较大者，它仍在 $R$ 内，损失在允许范围内。

若 $j>0$ 且 $\beta\|f'\|_\infty\le 2^{(p/2)^{64}}$，则以此集合和 $f'$ 进入下一轮。注意 (8) 用了 $w_f\le w_{\mu_{A'}}$。旧轮的 $C$ 既不参加新卷积，也不参加下一轮局部大谱所用的频率表。

否则，若 $j>0$，有 $\beta\|f'\|_\infty\ge2^g$，其中 $g=(p/2)^{64}$。若 $j=0$，由 (8) 有 $\beta\|f'\|_\infty\ge17/16$，取 $g=1$。由于 $\alpha'\ge(1023/1024)\alpha$，在某个 $C$ 的平移内取得的相对密度 $\alpha_1=\alpha'\beta\|f'\|_\infty$ 满足
$$
 2^g\alpha^{65536}\le\alpha_1^{65536}.
$$
取平移交集，仍然没有三项等差数列。前篇第 3 节中更早取得的直接增密也满足 $g=1$ 的结论。

## 6. 总秩和停止

由 $wh=q^2r$ 和 $r=p^{32}$，每轮辅助集合的新增秩至多
$$
 8d^2(H+3)\ll p^{17}q^6 r=p^{49}q^6\le2^{64}g q^6.
$$
在最后一步不等式中，对一个尚未结束的辅助轮也可暂取 $g=(p/2)^{64}$。于是每个辅助轮所需秩至多 $O(q^8)$。真正留下的增密步中 $\sum g\le65536q^2$，因此任意时刻的总秩，包括新增频率在内都至多 $O(q^8)$。取上述参数可用 $2^{400}$ 作为每单位 $g q^6$ 的常数，全部秩都在 $2q^{20}$ 以内。前篇第 2 节所需正则化和局部大谱条件始终成立。

每次增密尺度增加至多 $14s$，最终尺度为 $O(q^2\log q)$。停止时 $B'_1$ 大小小于 $2^{2q^2+4}$，由体积下界得到 $\log n\ll q^{10}(1+\log q)$。选取最小 $B_0\ge8$ 使 $q^2\ge\lceil\log(12M/|E|)\rceil$，则 $q^2\ll\log(12M/|E|)$。这就给出 (1)。在着色情形，取前 $\lceil2N/3\rceil$ 项内最大的色类，则 $|E|\ge M/h(N)$。若 $\log(12h(N))\le\log N$，在右端用 $1+\log\log N$ 上界重对数因子，再取五次根即可。反之下界直接成立。

## 7. 整数结论和证明位置

记 $\ell(t)=\lfloor\log_2 t\rfloor$，$P(L)=2^{460}(2^{512})^5(\ell(L)+8)L^5+1$。在 [Restart.Main](../../formal/PathWeaverFormal/Roth/Restart/Main.lean) 中证明了

* `Restart.three_free` 给出 $\ell(M)\le P(\ell(M)+5-\ell(|E|))$。
* `Restart.lower` 给出 $\ell(N)\le P(\ell(h(N))+5)$。

取 $B_0=\max(8,\lfloor\ell(L)/64\rfloor+1)$，此时 $L\le q^2\le 2^{512}L$ 且 $B_0\le\ell(L)+8$。第 6 节对应的体积上界为 $M\le 2^{2^{460} B_0q^{10}}$。$N\le2M$ 时多出的一个单位由 $P(L)$ 的末项吸收。上面两式的公理检查均只列出 `propext`、`Classical.choice` 和 `Quot.sound`。依赖于实数对数的渐近写法由这两式在纸面上推出。

下表的路径都在 [Roth/Restart](../../formal/PathWeaverFormal/Roth/Restart/) 下。早期的 `Roth.three_free` 与 `Roth.lower` 两条 $2/11$ 次幂定理保持可用。新证明沿用其初等工具和产生初次高矩的引理。

| 环节 | 模块 |
|---|---|
| 整数概率表和联合通过计数 | `Source`、`Tests`、`Sift` |
| 能量记录和两次筛选 | `Record`、`Slice`、`Crop` |
| 可调精度抽样、加权反演和谱传递 | `Smoothing`、`Fourier`、`Transmit` |
| 两种步长、回退量和斜率 | `Parameters`、`Coarse`、`CoarseSlice`、`Fine`、`FineSlice` |
| 误差累积与下一轮的初始集合 | `Target`、`Send` |
| 秩代价、频率精度与重启 | `Charges`、`Extend`、`Rounds` |
| 单步增密、停止与整数区间 | `Stage`、`Iteration`、`Main` |

两个实现细节有助于复查。`Source.restart` 直接取分子 $|B'|m(x)$、分母 $|B'|U$、检查指标范围 $0\le i,j<2^h U$，避免另取最大值。这与第 2 节相同，单点通过数和二点通过数分别按比例和比例的平方放大，筛选损失仍满足所需上界。`Transmit.quiet` 直接用 $1-2\eta_j$ 下界平滑系数的模平方，(8) 中相应使用 $1-6\eta_j$。`FineSlice` 在反推能量记录时保留严格不等式的整数富余。
