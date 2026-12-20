# Erdős 第 160 号问题交接记录

2026-12-20 · PathWeaver / JSP-000158 · 工作区分支 `main` · 未提交

**本次交接点**　四项问题的常数倍增长阶仍未闭合。新增以下推导，正文中的原四项上下界保持不变。

* [三种配对的联合能量](research/jsp158/COMPANION-ENERGY.zh-CN.md)给出依赖着色的加权图及负谱必要条件。Lean 入口为 CompanionEnergy.identity、mass_bound、negative 和 optimal。仍需与着色无关的负谱控制。
* [固定窗口](research/jsp158/FIXED-WINDOW.zh-CN.md)在低秩增密失败时，将所有矩下界放在同一窗口，允许任意固定 $\theta<1/2$ 且 $\theta>0$。二择一中的体积预算降为 $O_\theta(2^J L^3\log(2L))$。Lean 的 Roth.SymmetricDeletion.retained 只覆盖消去、保留位置和权重恒等式。[大矩例子](research/jsp158/LARGE-MOMENT-EXAMPLE.zh-CN.md)说明仅凭矩下界和密度无法保证用 $o(L^2)$ 个生成元捕捉常数量级的谱质量。该例允许三项数列。
* [不同长度共用分桶](research/jsp158/COMMON-SPAN.zh-CN.md)把上界推广至跨度 $H\le\sqrt T/k^{5/2}$，其中 $T=\lceil\log_2 N\rceil,\ k=\lceil\log_2 T\rceil$。所有落在区间内的项至多一对同色，对数用色数为 $O(T^{2/3}H^{2/3}k^{5/3})$。取 $H=3$ 不改善四项指数。

上述实数推导均为纸笔手稿，待独立审阅。后续宜保留无三项数列带来的卷积负偏差，研究它能否与同窗大矩同时成立。不能将第二项中的条件性数值界计为无条件结果。

**此前交接点**　[随机图游走的有限和公式及中文证明](research/jsp158/WALK-MOMENTS.zh-CN.md)给出对每个 $N\ge4$，只用 $N$ 定义的有理数 $R_N$ 满足
$$
 0<R_N-h(N)\le\frac{\ln N+1/2}{N}<\frac12 .
$$
因而最少用色数为 $\lfloor R_N\rfloor$，原题最大保证组数为 $\lfloor R_N\rfloor-1$。公式有精确误差界，仍依赖高阶矩对极值的逼近。即使使用稀疏版本，求和图数也超过任意固定次数的多项式。**尚未求出通常意义下的显式增长阶。** 目前 $\log h(N)$ 对 $\log N$ 的上下界主指数仍为 $1/4$ 和 $2/3$。

**此前验证范围**　有限和公式是纸笔证明，待独立审阅，未形式化。此前 Lean 根模块构建通过，共 604 项任务，覆盖第 2 节标明的整数定理。

**阅读顺序**　核对这一步时先读下方第 1.1 节和[完整公式证明](research/jsp158/WALK-MOMENTS.zh-CN.md)。继续攻增长阶时读[二重提升](research/jsp158/LIFTED-CHECKS.zh-CN.md)、[下界手稿](research/jsp158/ROTH-REFINE.zh-CN.md)和[加权零和子列](research/jsp158/WEIGHTED-BRIDGE.zh-CN.md)。[研究目录](research/jsp158/README.md)列有历次结果。

## 1. 原题和验收标准

[Erdős 1989 年论文第 143 页](https://combinatorica.hu/~p_erdos/1989-35.pdf#page=12)询问，把 $1,\ldots,N$ 分成多少个非空组，仍能保证某两个不同组的并含有四项等差数列。

记 $h(N)$ 为使每条正公差四项等差数列至少出现三种颜色所需的最少颜色数。代码将区间平移为 $\{0,\ldots,N-1\}$。对 $N\ge4$ 和 $2\le r\le N$，每种恰分成 $r$ 组的划分都有上述保证，当且仅当 $r<h(N)$。一条单色数列也包含在某两组的并中。反方向利用拆分色类保持合法性。

用户要求找到有独立数学内容的明确函数 $F$，并将 $h(N)$ 从上下两侧限制在 $F(N)$ 的常数倍内。即使以后证明 $\log h(N)=\Theta(G(N))$，取指数后上下界中的常数仍可能不同。要推出 $h(N)=\Theta(F(N))$，等价地需要 $\log h(N)=\log F(N)+O(1)$。

### 1.1 有限和公式和证明要点

对顶点集 $\{0,\ldots,N-1\}$ 上的每张无向简单图 $G$，记 $s_i$ 为到 $i$ 距离至多二的点数，包含 $i$。令 $P_{ij}=1_{\operatorname{dist}_G(i,j)\le2}/s_i$。对每条非平凡四项等差数列 $S$，令 $z_S$ 为其中图距离至多八的无序点对数。写 $m=\binom N2$，$e(G)$ 为边数。取
$$
 \begin{aligned}
 X(G)&=\sum_i P_{ii}+\tfrac12\sum_i\left|1-\sum_j P_{ji}\right|
          +\sum_S\binom{z_S}2,\\
 S_t&=\sum_G (N-1)^{m-e(G)}
            \left(1-\frac{X(G)}{16N^2}\right)^t,\\
 R_N&=16N^2\left(1-\frac{S_{16N^4+1}}{S_{16N^4}}\right).
 \end{aligned}
$$

1. 取极大的两两图距离大于四的点集。它们的闭二阶邻域不交，前两项控制所选点数。全图可按距离至多四分配到这些点，同色两点距离至多八。
2. 第三项支付违规数列所需的新颜色。两色各出现两次时任选一点，三加一时从三点中选一点，四点同色时选两点。合并去重后每个选中点用独有的新颜色，得到 $h(N)\le X(G)$。
3. 在最优着色的每个颜色类中连一棵星形树，单点类不连边。所得 $G_*$ 有 $N-h(N)$ 条边，且 $X(G_*)=h(N)$。
4. 各边以 $1/N$ 独立出现时，$\ln(1/\Pr(G_*))\le N(\ln N+1/2)$。用幂均值不等式控制相邻矩之比，得到首段误差界。两个和都限制到 $e(G)\le N-1$ 时，$G_*$ 的条件概率只会上升，误差界不变。

得到增长阶还需独立估计这个相邻矩之比与一的差，或用别的方法给出匹配的上下界。再次利用 $\min_G X(G)=h(N)$ 只能回到原问题。若要实际取整，(4) 中两项相减可能损失精度，应使用精确有理数或带误差界的计算。

### 1.2 先前的独立极值函数

[矩阵体积手稿](research/jsp158/VOLUME.zh-CN.md)给出 $F(N)\le h(N)\le F(N)+16$，从而 $h(N)\sim F(N)$。$F$ 在实对称矩阵上最小化奇异值的连续函数，允许非零的局部三阶子式。第 5 节证明 $F(4)<h(4)$。另一个整数矩阵最小秩问题给出 $R(N)\le h(N)\le R(N)+64$，见 [Volume.sandwich](formal/PathWeaverFormal/Volume/Main.lean)。这里的整数极值 $R(N)$ 与第 1.1 节的有理数 $R_N$ 是两个不同的量。连续版本是纸笔证明，待独立审阅。

## 2. 当前可引用的初等函数界

以下对数以 2 为底，$\ell x=\lfloor\log_2 x\rfloor$，$\ell^2x=\ell(\ell x)$。本地整数定理推出，对充分大的 $N$ 有

$$
\boxed{
 c\left(\frac{\log N}{\log\log N}\right)^{1/4}
 \le \log h(N)
 \le C(\log N)^{2/3}(\log\log N)^3(\log\log\log N)^{2/3}
}
$$

其中 $c,C>0$ 为绝对常数。两端主指数分别为 $1/4$ 和 $2/3$。以下区分 Lean 中的有限整数不等式和从它们推出的实数结论。手稿尚待独立审阅，未作优先权判断。

### 上界

[二重提升手稿](research/jsp158/LIFTED-CHECKS.zh-CN.md)给出纸笔上界 $\log h(N)\ll(\log N)^{2/3}(\log\log N)^{5/3}$。利用 Ramanujan 图的二重提升，使每次把向量平分后仍可按同一局部编号在顶点求和。各列宽度与记录长度均按几何级数下降。该版引用 Marcus、Spielman、Srivastava 的定理，未形式化。

记 $z=\ell^2N$。[Balanced.logarithmic](formal/PathWeaverFormal/Alternating/Balanced/Main.lean) 对 $z\ge128$ 给出 $(\ell h(N))^3\le 2^{483}(\ell N)^2 z^9(\ell z+1)^2$。加权集合计数、块数递推和进制参数见[整数版本](research/jsp158/BALANCED-CHECKS.zh-CN.md)第 6 节。

[圆周折叠手稿](research/jsp158/FOLDED-CHECKS.zh-CN.md)进一步得到纸笔上界 $\log h(N)\ll(\log N)^{2/3}(\log\log N)^2(\log\log\log N)^{1/3}$。圆周坐标保留小数部分，小尺度使用光滑圆周参数，大尺度用平移折叠，只为大尺度复制表。此版尚未经 Lean 验证。

以下为此前的界，保留以对照旧参数。

[Alternating.Checks.logarithmic](formal/PathWeaverFormal/Alternating/Checks/Main.lean) 在 $\ell^2N\ge54$ 时证明

$$
 (\ell h(N))^3\le 2^{489}(\ell N)^2(\ell^2N)^{27}.
$$

取立方根，再用 $\log h(N)<\ell h(N)+1$ 即得实数上界。除以 $\log N$ 后右端趋于零，结合 $h(N)\ge1$ 得 $\gamma=0$。

### 下界

[加权零和子列手稿](research/jsp158/WEIGHTED-BRIDGE.zh-CN.md)证明了局部矩的二择一结论。对 $L=\lceil\log_2(12M/|E|)\rceil$ 和 $0\le J\le\lfloor\log_2 L\rfloor$，若 $\log M$ 超过 $C2^J L^3(J+1)\log(2L)$，则有一步的中心化自相关矩在指定的 $J$ 次换窗倍阶中每次都增长超过 $2^{1/3}$ 倍。证明用加权元组直接提取生成频率。尚未排除连续增长，不能将条件性数值界当成下界改进。

令 $P(x)=2^{353}(2^{512})^4(\ell x+8)x^4+1$。[Roth.Restart.Harmonics.lower](formal/PathWeaverFormal/Roth/Harmonics/Main.lean) 对每个 $N>0$ 证明

$$
 \ell N\le P(\ell h(N)+5).
$$

因 $h(N)\le N$，有 $\ell(\ell h(N)+5)+8=O(\log\log N)$，移项取四次根即得所列下界。同文件的 `three_free` 对任意非空、无非平凡三项等差数列的 $E\subseteq\{0,\ldots,M-1\}$ 证明

$$
 \ell M\le P(\ell M+5-\ell |E|).
$$

取 $M=\lceil2N/3\rceil$。前 $M$ 个数内任一正公差三项数列都能向右延长成区间内的四项数列，因此每个色类在此前缀内都满足条件，且最大色类至少有 $M/h(N)$ 个元素。这个下界只用了单个色类的限制。

## 3. 已完成的归约与代码入口

下表定理名省略公共前缀 `PathWeaverFormal.`。

| 已完成事项 | 文件与定理 | 使用范围 |
|---|---|---|
| 非空分组与着色的等价 | [PairConflict](formal/PathWeaverFormal/PairConflict.lean) 的 `forces_iff`、`original_threshold` | $N\ge4$ 时最大组数为 $h(N)-1$ |
| 整数对冲突图 | [PairConflict](formal/PathWeaverFormal/PairConflict.lean) 的 `legal_iff_independent`、`conflict_iff` | 同色无序对在每条四项数列的六对中最多占一对 |
| 覆盖与对偶 | [FractionalConflict](formal/PathWeaverFormal/FractionalConflict.lean) 的 `integral_cover`、`rounding`、`dual_lower`、`lower` | 整数覆盖、有理多重覆盖舍入、弱对偶证书，及 $M\le h(N)r_3(M)$ |
| 分块选择器存在性 | [FiniteTables](formal/PathWeaverFormal/FiniteTables.lean)、[GridSelection](formal/PathWeaverFormal/GridSelection.lean)、[SubpolynomialGrowth](formal/PathWeaverFormal/SubpolynomialGrowth.lean) 的 `selector`、`at_scale_unconditional`、`h_subpolynomial` | 已解除 [BlockSelector.at_scale](formal/PathWeaverFormal/BlockSelector.lean) 的选择器假设，见[分块手稿](research/jsp158/GAMMA.zh-CN.md) |
| 早期显式误差目标 | [QuantitativePrimeProgression](formal/PathWeaverFormal/QuantitativePrimeProgression.lean)、[UnconditionalGrowth](formal/PathWeaverFormal/UnconditionalGrowth.lean) 的 `h_pow_le_explicit` | $t\ge1,\ N>2^{58240t^2}$ 时 $h(N)^{21t}\le N^{5t+21}$，见[手稿](research/jsp158/EXPONENT.zh-CN.md) |
| 受限模型下界 | [配对解码](research/jsp158/PAIRED-SELECTORS.zh-CN.md)、[选择器](research/jsp158/SELECTOR-LOWER.zh-CN.md)、[循环数位](research/jsp158/PARITY-FIBERS.zh-CN.md) | 只在各自规定的查询或进位模型内成立，尚无从任意合法着色出发的保成本反向归约 |

## 4. 两条主证明如何继续读

### 上界的开销在哪里

[CHECKS 第 2 至 8 节](research/jsp158/CHECKS.zh-CN.md)给出了完整构造。数位标签和平方范数先将至多两色的数列限制成逐坐标等差的 ABBA。剩余目标是在 $b\ne c$ 时排除外点 $a,d$ 同标签且内点 $b,c$ 同标签。

1. 每层把原整数块平分成两个子块，另附加少量稀疏和。只在观察块时临时换进制，避免把某层的进位误差传给下一层。
2. 外侧用整数格球壳分桶。外点合格且标签相同、内点在该块的进位记录相同时，内点 $b$ 的标记恰好说明此块在 $b,c$ 间发生变化。这个局部条件不可删去。
3. 标记比例若首次降到阈值以下，就有足够多的局部矛盾可抽查。比例始终足够高时，直接抽查末层块的完整值。每个内点选一串编号命中所有外侧轮次，选择只依赖该内点。
4. 在 $N\le 2^{2^{18k}}$ 时取 $D=2^{12k}$、$6k$ 层、第 $i$ 层 $(8k+i)2^i$ 个块、每个和 $J=2^{16+2(\ell k+1)}$ 个求和位置。单个球壳的扩张参数与 $\sqrt D$ 同阶，逐层检查和同时命中各轮的开销还引入 $k$ 的幂。

代码可沿 [Drop](formal/PathWeaverFormal/Alternating/Checks/Drop.lean) → [Sensor](formal/PathWeaverFormal/Alternating/Checks/Sensor.lean) → [Propagation](formal/PathWeaverFormal/Alternating/Checks/Propagation.lean) → [Budget](formal/PathWeaverFormal/Alternating/Checks/Budget.lean) → [Main](formal/PathWeaverFormal/Alternating/Checks/Main.lean) 阅读。

### 下界的开销在哪里

[ROTH-REFINE 第 3 至 8 节](research/jsp158/ROTH-REFINE.zh-CN.md)同时包含变阶筛选与最新的倍频计数。该文对应的最终入口在 `Roth/Harmonics/Main.lean`。旧的 `Roth/Refine/Main.lean` 仍多损失一项迭代对数。

1. 写 $L=\log_2(12M/|E|)$。在局部 Bohr 集内，由无三项等差数列得到自相关高矩，再筛出能量增大的集合。初次筛选的对数大小损失约为 $L^2$。
2. 联合比较带峰值限制的概率密度与参照集合，选取能量分数稳定的区间。中心化张量估计控制坏行，按命中概率调整矩阶，逐轮缩小平移候选集。
3. 把接近满值的傅里叶系数按二进倍频成组计数，再在循环群内处理取根。平滑后若未充分增密，就能以更低峰值取得更高分数，违反稳定性。
4. 在手稿参数下，总秩上界约为 $O(L^3)$，终止时对数半径损失约为 $O(L\log L)$，相乘给出 $O(L^4\log L)$。要提高主指数，需要改进其中至少一项或改变体积估计。

## 5. 尚未证明的方向

就新公式而言，已证的是从最优着色构造的特定图对高阶矩有足够贡献。仍缺少对低 $X(G)$ 图族的整体计数。如果能直接对给定增长尺度 $f(N)$ 证明 $1-S_{16N^4+1}/S_{16N^4}\asymp f(N)/N^2$，就能闭合原目标。通常随机图的平均返回概率不足以控制高阶矩。

矩阵刻画提供了另一条路线。若对任意允许的实矩阵证明谱代价下界，或构造体积总量不超过一且谱代价小的矩阵，就能直接给出 $h$ 的相应估计。估计一次局部块时要先做全矩阵乘方，不能忽略块外代表点。

以下各项均为研究设想，不能当作现有引理调用。

- **全局下界。** 尝试给每个允许的冲突独立集构造统一有效的对偶权重，利用所有色类的相互限制。目前的前缀证书只恢复三项数列自由集界。若只改进分数覆盖，还须计算舍入时对 $h(N)$ 本身的损失。
- **降低上界。** 每层 $O(2^i)$ 个块已经做到。继续优化求和位置数与抽查次数只能改变迭代对数因子。设 $T=\log N$，在现有估计中忽略这些因子，外侧代价为 $T/\sqrt D$，内侧代价为 $D$。两项在 $D=T^{2/3}$ 时平衡。这是现有上界估计的限制，并非一般着色的下界。
- **改善筛选。** 最近在研究能否使平滑直接保留初始高矩，或在多次小幅增密时减少旧频率的半径收缩。目前只证明保留所选参照集的能量，尚未证明保留产生它的高矩。
- **双向归约。** 从任意合法着色提取选择器时，必须同时控制查询数和标签长度。只证明某族构造需要较多颜色，无法据此给出一般 $h(N)$ 的下界。

## 6. 构建、审计与工作区

- 2026-12-20，本地根模块构建已通过，604 项任务完成。新增的 `Balanced.at_scale`、`Balanced.logarithmic` 仅依赖 `propext`、`choice` 和 `Quot.sound`。纸笔版本的实数分桶与二重提升不属于此构建。

- Lean 工具链为 [leanprover/lean4:v4.36.0](formal/lean-toolchain)。核心库无 Mathlib 依赖。[根模块](formal/PathWeaverFormal.lean)已导入 `Alternating.Balanced.Main`、`Alternating.Checks.Main` 和 `Roth.Harmonics.Main`。
- 新增的根模块导入为 `PathWeaverFormal.Volume.Main`。`Volume.sandwich` 给出整数极值函数的双边界，`Volume.original` 处理原题最大分组数。此前的 588 项构建记录只覆盖加入矩阵部分之前的版本。
- 构建日志中 `Checks.logarithmic`、`Checks.at_scale`、`Harmonics.lower`、`Harmonics.three_free`、`PairConflict.original_threshold`、`PairConflict.conflict_iff`、`SubpolynomialGrowth.h_subpolynomial`、`UnconditionalGrowth.h_pow_le_explicit` 的 `#print axioms` 仅列出 `propext`、`Classical.choice` 和 `Quot.sound`。打开 `Classical` 的文件中显示为 `choice`。这些定理未列出 `sorryAx`。
- 工作区有已修改文件及大量未跟踪的 Lean 源文件和中文手稿。交接时保留完整工作树，单独复制 `git diff` 会遗漏未跟踪文件。此次未提交、未推送。
- 后续源码变动后若需复现，在仓库根目录执行以下命令。已通过的构建无需原样重跑。

```powershell
Set-Location -LiteralPath formal
lake build PathWeaverFormal
```

## 7. 外部来源

[原始问题](https://combinatorica.hu/~p_erdos/1989-35.pdf#page=12)用于核对量词。[Davis 项目](https://itsdavis.com/solved-conjectures/results/ruzsa-uniform-progressions/)和[四项特化](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/ruzsa-uniform-progressions/erdos-160/colouring.md)给出了早期分块构造的背景。[Raghavan 预印本](https://arxiv.org/pdf/2603.27045#page=2)与[公开研究记录第 32、33 条](https://github.com/555tery/quandle-orbit-series/issues/135)涉及自相关筛选、球壳和多层抽样思路。本文报告的是本地 Lean 定理和据此作出的纸笔推导，外部项目没有在此次交接中重新构建。
