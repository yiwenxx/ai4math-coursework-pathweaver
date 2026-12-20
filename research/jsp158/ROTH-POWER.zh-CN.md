# 在小峰值阶段倍增谱矩

2026-12-20 · 研究手稿 · 待独立审阅

[中心化矩和区间宽度](ROTH-CLUSTER.zh-CN.md)进一步将下界提高到 $\log h(N)\gg(\log N/(\log\log N)^2)^{1/4}$，其证明无需本文的倍增步骤。

## 1. 结果

记 $\ell(x)=\lfloor\log_2 x\rfloor$，$K=2^{460}(2^{512})^5$，并令
$$
 s_*(L)=8\max\{j\in\mathbb N:65536j^2\le\ell(L)\}.
$$
设 $E\subseteq[0,M)$ 非空且无三项正公差等差数列。对于 $L=\ell(M)+5-\ell(|E|)$，有
$$
 \boxed{\ell(M)\,2^{s_*(L)}\le 2K L^5.} \tag{1}
$$
对于四项着色问题，令 $L=\ell(h(N))+5$，则
$$
 \boxed{\ell(N)\,2^{s_*(L)}\le 2K L^5\qquad(N\ge1).} \tag{2}
$$

这两条整数命题已经在本地 Lean 内核中验证，见 [Restart.three_free_sharp、Restart.lower_sharp](../../formal/PathWeaverFormal/Roth/Restart/Main.lean)。下文说明它们为什么成立，以及由此得到的实数渐近推论。本文与[能量极值](ROTH-ENVELOPE.zh-CN.md)第 1 至 4 节和[迭代平滑](ROTH-RESTART.zh-CN.md)第 1 至 5 节合读。前两篇给出了背景、外部工作出处和下文所用的初等工具。本文不作优先权声明。

新步骤适用的情形是已经有了一个相对较小的集合 $X$ 满足 $\mathcal E_f(X)>1$，且 $f$ 的峰值上界已经有所降低。若只按 $X$ 的大谱截断，所需秩可能随峰值上界线性增长。我们换一个测试集合，让傅里叶系数模的幂次逐轮加倍。最后在固定阈值 $1/2$ 上截断即可。

## 2. 经过平移平均的检查表

沿用迭代平滑篇的记号。$G$ 是有限奇阶循环群，$\beta=|B'|/|G|$，$f$ 是非负有理值概率密度，$\beta\|f\|_\infty\le2^h$。写
$$
 F(t)=\beta(f\circ f)(t)=\sum_k w(k)\chi_k(t),\qquad
 w(k)=\beta|\widehat f(k)|^2,\qquad
 \sum_k w(k)=F(0)\le2^h.
$$

称一个非负函数 $P$ 具有如下检查表，若存在有限个检查，每个 $x$ 通过恰好 $a$ 个左检查，每个 $y$ 通过恰好 $a$ 个右检查，共同通过数为 $J(x,y)$，且
$$
 P(x-y)=cJ(x,y),\qquad a^2c=b,\qquad b/a\le2^h ,
$$
其中 $a,b$ 为正整数，$c>0$。迭代平滑篇第 2 节证明了 $F$ 有这样的表。对任意 $u\in G$，用 $x+u$ 替换左输入，便得到 $P(t+u)$ 的表。对任意非空有限集合 $X$ 及任意映射 $\sigma:X\to G$，函数
$$
 t\longmapsto \mathbb E_{i\in X}P(t-\sigma(i))
$$
也有这样的表。把 $i$ 加入检查指标，以 $y+\sigma(i)$ 作右输入，$a,b$ 同乘 $|X|$，$c$ 除以 $|X|$ 即可。

因此，能量极值篇第 4 节的均值筛选对这些核仍成立。具体地说，对正整数 $v$ 和非空 $T$，如有
$$
 H=\mathbb E_{x,y\in T}P(x-y+u)^v\ge1,
$$
则存在 $Y,Z\subseteq T$，各占比至少 $2^{-hv-2}$，且
$$
 H\le2\left(\mathbb E_{y\in Y,z\in Z}P(y-z+u)\right)^v. \tag{3}
$$
这里只使用检查表的行和与共同通过数。固定平移和平均平移的数量都不影响 $h$。

## 3. 缩小测试区域

设 $U,X,T$ 非空，满足
$$
 |U|\le2^d|X|,\qquad X-(T-T)\subseteq U.
$$
写 $m=\mathbb E_{x\in X}P(x)\ge17/16$。对于非负整数 $l$ 置
$$
 \epsilon_l=2^{-10-l},\qquad v=2^{10+l}(d+1).
$$
则有 $u\in U$ 和 $Y,Z\subseteq T$，各占 $T$ 的比例至少 $2^{-hv-2}$，且
$$
 \mathbb E_{y\in Y,z\in Z}P(y-z+u)\ge (1-\epsilon_l)m. \tag{4}
$$

事实上，任意固定 $x,y\in T$，在 $u\in U$ 的和中只取 $X-(x-y)$ 上的项，再用幂平均不等式，得
$$
 \mathbb E_{u\in U}P(x-y+u)^v\ge 2^{-d}\mathbb E_{a\in X}P(a)^v\ge 2^{-d}m^v.
$$
于是在 $x,y$ 上平均后，有一个 $u$ 使 $H\ge2^{-d}m^v$。因为 $(1+\epsilon_l)^{2^{10+l}}\ge2$，故 $H\ge1$。由 (3) 开 $v$ 次根，损失因子至多 $1+\epsilon_l$，其倒数至少 $1-\epsilon_l$。这证明了 (4)。

这里自由选择 $u$ 很重要。新的 $T$ 可以比 $U$ 小很多。筛选得到的两个集合都在 $T$ 内，下一步的相对大小损失也都以 $T$ 为基准。

## 4. 倍增谱矩

对非空 $X$ 记 $a_X(k)=\mathbb E_{x\in X}\chi_k(x)$，令
$$
 M_t(X)=\sum_k w(k)|a_X(k)|^{2t}\qquad(t\ge1).
$$
$M_1(X)=\mathcal E_f(X)$。对 $i\ge0$ 定义
$$
 t=2^i,\qquad m_i=17/16+16\epsilon_i.
$$
假设 $M_t(X)\ge m_i$。构造核
$$
 P(x)=\mathbb E F\left(x+\sum_{r=1}^{t-1}x_r-\sum_{r=1}^{t}y_r\right)
$$
其中 $x_r,y_r$ 独立均匀取于 $X$。第 2 节表明 $P$ 有同样成本的检查表，直接展开给出
$$
 P(x)=\sum_k w(k)|a_X(k)|^{2t-2}\overline{a_X(k)}\chi_k(x),
 \qquad \mathbb E_X P=M_t(X).
$$
取第 3 节中的 $l=2i$。令 $a=|a_X(k)|$、$b_1=|a_Y(k)|$、$b_2=|a_Z(k)|$。对 (4) 的左侧用傅里叶展开并取绝对值，得到
$$
 (1-\epsilon_{2i})M_t(X)\le\sum_k w(k)a^{2t-1}b_1b_2 .
$$
对每个 $k$ 用初等不等式
$$
 2t\,a^{2t-1}b_1b_2
 \le (2t-1)a^{2t}+(b_1 b_2)^{2t}
 \le (2t-1)a^{2t}+\tfrac12(b_1^{4t}+b_2^{4t}).
$$
第一步是幂函数的切线不等式。对非负 $x,y$，$x^{n+1}+ny^{n+1}-(n+1)y^nx\ge0$ 可由 $n=0$ 归纳，把前一式乘 $x$，再加 $(n+1)y^n(x-y)^2$ 即得下一式。第二步用平方非负。

加权求和并消去公共项，有
$$
 \max(M_{2t}(Y),M_{2t}(Z))\ge (1-2t\epsilon_{2i})M_t(X)
 \ge(1-2\epsilon_i)m_i\ge m_{i+1}. \tag{5}
$$
这里没有把 $X$ 的能量上界换成全谱权重上界。保留同一个 $M_t(X)$ 是抵消 $2t-1$ 项的关键。选出 (5) 中较大的一侧即可迭代。

## 5. 预算和停止时的谱

迭代平滑篇中的 $B_0$ 这里简写为 $b$，满足 $b\ge8$。令
$$
 q=2^{32b},\quad s=1024b+1,\quad j_0=\max\{j\ge0:1024j^2\le b\}.
$$
从 $j=b$ 开始，对所有 $j>j_0$ 沿用迭代平滑篇第 3 至 5 节。若提前取得增密，转入第 6 节。否则到达 $j=j_0$，有 $h=2^{64j}$，$f$ 的峰值满足第 2 节，$w(k)\le w_{\mu_{A'}}(k)$，并有
$$
 X_0\subseteq W^{1/2},\quad |W|\le 2^{D_j}|X_0|,\quad
 M_1(X_0)\ge T_j\ge35/32\ge m_0.
$$

置 $a=64j+4$。令 $W_i$ 为与 $W$ 同一频率表、尺度 $e_W+3is$ 的正则集，$W_0=W$。第 $i$ 步在第 3 节中用 $U=W_i^+$ 和 $T=W_{i+1}$。由 $X_i\subseteq W_i^{1/2}$ 以及 $2\cdot 2^{-e_W-3(i+1)s}\le2^{-e_W-3is-s-1}$，有 $X_i-(T-T)\subseteq U$。

逐步维持 $|W_i|\le 2^{d_i}|X_i|$，其中
$$
 d_i=2^{45+128b+(192j+32)i}.
$$
初始时 $D_j\le2^{42}q^4\le d_0$。由 $|U|\le2|W_i|$，可取第 3 节中的 $d=d_i+1$，$v=2^{10+2i}(d_i+2)$。对 $i<a$ 有
$$
 hv+2\le d_{i+1}.
$$
故第 4 节选出的 $X_{i+1}\subseteq W_{i+1}$ 满足新的大小条件和 $M_{2^{i+1}}(X_{i+1})\ge m_{i+1}$。整个过程只保留其中一个集合。

取 $Y=X_a$，$t=2^a\ge h+10$。在 $|a_Y(k)|<1/2$ 时，$2^t|a_Y(k)|^{2t}\le1$，故
$$
 \sum_{|a_Y(k)|\ge1/2} w_{\mu_{A'}}(k)
 \ge M_t(Y)-2^{-t}\sum_k w(k)
 \ge 17/16-1/1024.
$$
用能量极值篇第 2.2 节，新增秩至多 $32(d_a+3)$。可以选择与原有频率表扩张相应的正则集 $C$，其尺度为 $e_W+256bs$。这是因为 $3a+5\le256b$，仍有足够的精度余量。由该篇第 7 节，大谱上的 $|a_C(k)|^2$ 至少为 $511/512$。因此 $\mathcal E_{\mu_{A'}}(C)\ge33/32$，在某个平移上实现至少该倍数的密度，步进增益可取 $g=1$。

## 6. 统一计费和总体积

每单位增益预留秩
$$
 R=2^{380+192b-12j_0}.
$$
这一预算同时覆盖两种停止方式。

* 在旧的辅助轮 $j>j_0$，若平滑峰值超出下一轮门槛，取 $g=2^{64(j-1)}$。迭代平滑篇第 5 节中的 $d=2^{45+3j}$，平移集合的损失 $H$ 满足 $H+3\le2^{168+192b+43j}$。所以 $8d^2(H+3)\le 2^{261+192b+49j}\le Rg$。为统一尺度，辅助轮也把最后的正则集选到 $e_W+256bs$，只会提高频率精度。
* 在矩阶倍增后的停止步骤，$j=j_0$，有
  $$
    (192j+32)(64j+4)=12288j^2+2816j+128\le16b+128 .
  $$
  因此 $32(d_a+3)\le2^7d_a\le R$。最初的直接增密不增加秩。

未保留的辅助轮只需临时使用相应的频率表。与迭代平滑篇相同，前缀总增益至多 $65536q^2$，真正累积的秩至多
$$
 1+65536q^2R\le2^{397+256b-12j_0}.
$$
所有临时秩仍小于 $2q^{20}$，正则化所需条件一直成立。每次增密的尺度增量至多 $(6+256b)s$。若停止前的尺度为 $e$、秩为 $d$，由
$b<1024(j_0+1)^2\le 2^{10+2j_0}$ 可得
$$
 6(e+2s+2)\le 2^{40}b^2q^2\le2^{60+4j_0+64b}.
$$
用能量极值篇的停止条件和体积估计，得到
$$
 \ell(M)\le \log_2 n\le 2^{170}q^2+6d(e+2s+2)
 \le 2^{460+320b-8j_0}.
$$

对于 (1)，取 $b=\max(8,\lfloor\ell(L)/64\rfloor+1)$。有 $L\le q^2\le2^{512}L$，$12M\le2^L|E|$，$s_*(L)\le8j_0$，所以得到 (1)。对于 (2)，取 $M=\lceil2N/3\rceil$，选大小为 $r_3(M)$ 的无三项等差数列集合，由 $M\le h(N)r_3(M)$ 得 $12M\le2^Lr_3(M)$。按同样的 $b$ 选择规则，由 $N\le2M$ 在对数上最多多出一个单位，两式统一使用因子 $2K$。

## 7. 从整数式换元

由 $1024s_*(L)^2\le\ell(L)<1024(s_*(L)+8)^2$ 和 (2)，先有 $L\gg(\ell(N))^{1/5}$，于是 $\ell(L)\ge\frac15\log_2\ell(N)-O(1)$。再把 $s_*(L)>\sqrt{\ell(L)}/32-8$ 代回 (2)，取五次根并吸收常数，即得对某绝对常数 $c>0$ 和充分大的 $N$，
$$
 \boxed{\log h(N)\ge (\log N)^{1/5}\exp(c\sqrt{\log\log N}).}
$$
换用自然对数只会改变常数。类似地，(1) 给出对充分大的 $M$，
$$
 |E|\le M\exp\!\left(-(\log M)^{1/5}\exp(c'\sqrt{\log\log M})\right).
$$
这次改进依然只利用单个色类。与[薄球壳上界](THIN-SHELL.zh-CN.md)之间的差距尚未消除。

## 8. 形式化对应

模块位于 [Roth/Restart](../../formal/PathWeaverFormal/Roth/Restart/)，仍沿用仓库的有序域和有限求和实现。

| 证明步骤 | 模块 |
|---|---|
| 平均平移后的检查表 | `Panel`、`Mix`、`Sift` |
| 缩小测试区域，矩平均和误差 | `Tangent`、`Extract` |
| 平移核的有限傅里叶展开 | `Signals` |
| 加权切线不等式和倍增 | `Doubling`、`Tree` |
| 最后一次截断和峰值 | `Clear` |
| 切换条件、秩、精度 | `Charges`、`Extend`、`Rounds` |
| 外部增密、停止、嵌入和整数主定理 | `Stage`、`Iteration`、`Main` |

`#print axioms` 对两条加强定理只列 `propext`、`Classical.choice` 和 `Quot.sound`。`saving_lo` 和 `saving_hi` 验证上述根号界的整数形式。原有 `three_free` 和 `lower` 仍可用。实数对数和指数的渐近改写在第 7 节给出。
