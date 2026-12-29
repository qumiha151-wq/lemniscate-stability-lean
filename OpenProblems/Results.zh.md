# 从原论文的六个问题读起

[四页 PDF](Results.zh.pdf) · [论文目录](Topics.zh.md) · [原稿与定理对照](Completion.zh.md) · [核验范围](Verification.zh.md)

[Miura 与 Wheeler 原文第 1.2 节](https://arxiv.org/html/2404.12619v3#S1.SS2)讨论平面闭浸入曲线。下表把已有的双扭线稳定性也列入，并把自由流与正长度惩罚的迁移问题分开。点击每一行的定理可以直接查看结论中的量词和条件。

| 问题 | 结论 | 形式化入口 |
| --- | --- | --- |
| 转数为零时的双扭线是否局部稳定 | 原项目证明有限重覆盖的局部稳定性，另有谱隙渐近式 | [原证明](../Lemniscate/LemniscateStability.lean) · [谱隙](LemniscateSpectrum/LemniscateSpectrum/Theorem.lean) |
| 如何分类所有闭合自相似解 | 每个相似类有唯一的参数表示。有界能量下只有有限个解析参数块，固定能量时每块至多三个自由参数 | [返回条件](SolitonClassification/SolitonClassification/ArcCriterion.lean) · [双向对应](SolitonClassification/SolitonClassification/ArcAnswer.lean) · [解析分类](SolitonClassification/SolitonClassification/Moduli/Theorem.lean) |
| 所有解是否满足四次根长度上界 | 否。任取整数转数，均有光滑全时解在每个时刻恰有六个简单拐点，且 $L(t)/(t^{1/4}\log t)\to c>0$，常数可统一选取 | [任意转数](LengthGrowth/LengthGrowth/TwoEnds/AllTurnLimits.lean) · [长度、能量与圆周极限](LengthGrowth/Research/AllTurnLimits/README.zh.md) |
| 弧长质心能否逃向无穷远 | 能。有无穷多条互不相似的转数一初始曲线，质心横坐标为 $c(1+4t)^{1/4}$，各自的 $c>0$ | [解析构造](CentroidEscape/Research/Radial/README.zh.md) · [两点法](CentroidEscape/CentroidEscape/Intrinsic/Solution.lean) · [高精度界](CentroidEscape/CentroidEscape/ShortSolution.lean) |
| 自由流能否整条越过直线 | 能。初值可无自交，同时可指定长度、方向和任意大的间隔 | [自由迁移](Migration/Research/EmbeddedMigration/README.zh.md) · [有向版本](Migration/Research/FreeMigration/README.zh.md) |
| 正长度惩罚的闭曲线能否迁移 | 能。给定任意有界非负系数区间和间隔比，整个区间共用嵌入初值和时间。指定初始长度时要求它充分小 | [正惩罚迁移](PenalizedMigration/Research/EmbeddedPenalty/README.zh.md) |

## 分类的确切含义

固定膨胀率为一。由旋转率、起点曲率和速度的两个分量确定整条弧长轨迹，再选择一段正长度。将位置、切向、曲率和曲率导数的各项首尾差平方相加，要求和为零。对圆规定旋转率为零，对非圆在一个周期内的有限多个候选起点之间取规范最大值。这给出[唯一的有向遍历编号](SolitonClassification/Research/Analytic/README.zh.md)。另两种分类分别去掉重复遍历，以及进一步把反向和镜像视作同一图像。

每个解析参数块内的实坐标都可在开单位区间中独立取值。任一坐标组合都产生一个解，且能读回坐标。每块至多有四个自由参数，固定归一化长度或 $U=L\int k^2\,ds$ 后至多三个。[参数表的存在性](SolitonClassification/Research/Moduli/README.zh.md)使用了选择原理。它没有算出所有标签、维数和高能区域的形状，也没有判定正维解族是否实际存在。

[前两个能级](SolitonClassification/SolitonClassification/Minimum/Theorem.lean)是 $4\pi^2$ 和 $36\pi$，分别由单覆盖圆和伯努利双扭线给出。[第三能级](SolitonClassification/Research/Third/README.zh.md)满足 $36\pi<U_3\le16\pi^2$。已经证明它能达到。若低于二重圆的 $16\pi^2$，达到它的曲线必为[零转数且只遍历一次](SolitonClassification/Research/OneTurn/README.zh.md)。实际数值尚未确定。

### 对高能形状还能说什么

- **个数与自交。** 固定正的绝对绕数，拐点半数与之互素且充分大时，在规定的应力条件下，[镜面对称形状恰有三类](SolitonClassification/Research/ThreeShapes/README.zh.md)。另一个计数不要求对称。固定正相对应力下界和绝对转数 $N\ge1$，峰值应力充分大时，最短周期内的 $2M$ 个拐点对应[恰好 $M(N-1)$ 个横截双点](SolitonClassification/Research/CollisionCount/README.zh.md)。
- **应力和拐点。** 转角有界的闭解满足[应力间隙](SolitonClassification/Research/StressGapLaw/README.zh.md)。[转数为一的原始纯膨胀解](SolitonClassification/Research/DiameterTheorem/README.zh.md)达到最小渐近拐点比 $\sqrt{3\pi/8}$。
- **单一旋转分支。** 原证书中心两侧各 $5\cdot10^{-34}$ 的开区间内存在[可数稠密的实现集](SolitonClassification/Research/PitchDensity/README.zh.md)。同一分支在固定能量上界内[只有有限个闭合参数](SolitonClassification/Research/BranchCost/README.zh.md)。无理转角下，[延拓轨道的像闭包是闭圆环](SolitonClassification/Research/BranchAnnulus/README.zh.md)。
- **所有非圆解。** 固定 $EL=U/2$ 的上界，允许零旋转时，[旋转参数谱](SolitonClassification/Research/PitchSpectrum/README.zh.md)是有限个闭区间的并，允许单点。还可核查[统一能量间隙、最小值](SolitonClassification/Research/PitchAttainment/README.zh.md)和[通过同一非圆极限点的解析弧](SolitonClassification/Research/ZeroPitchArc/README.zh.md)。

## 长度与凸包的条件性结论

这些定理研究共同时间段上的高频流，假设归一化长度和应力都有正下界与统一上界。最后一项允许应力为零，另设条件。

| 适用对象 | 结论 | 核验入口 |
| --- | --- | --- |
| 同一条子列上的相位与能量 | 相位不增，物理时间内部能量损失没有奇异部分 | [相位](LengthGrowth/Research/MacroscopicPhase/README.zh.md) · [能量](LengthGrowth/Research/OptimalVelocity/README.zh.md) · [带标记的极限](LengthGrowth/Research/MarkedSquare/README.zh.md) |
| 内部紧时间区间 | 长度一致收敛，应力向量在空间 $L^2$ 中关于时间一致恢复 | [长度导数和应力](LengthGrowth/Research/ActualRecovery/README.zh.md) |
| 充分大的有限频率 | 整个闭时间段共用一个有明确半径的圆盘。两时刻严格包含另需时间间隔与较早时刻或初始力条件 | [共同圆盘](Migration/PhaseHulls/Research/CommonDisk/README.zh.md) · [严格包含](Migration/PhaseHulls/Research/StrictHulls/README.zh.md) |
| 应力允许为零 | 改用归一化能量下界及小应力耗散条件。极限可以有空间跳跃，原相位仍不增 | [零应力相位定理](LengthGrowth/Research/ZeroConclusion/README.zh.md) |

闭时间段光滑在这些定理中包含初端的局部光滑延拓。初端通量需用五阶导数，延拓在负时间无需满足流方程。更多限制见[对照说明](Audit/Scope.zh.md)。

## 计算与核验范围

长度、质心、自由迁移和正惩罚迁移分别有存在性定理。它们不必由同一条曲线实现。

**长度增长。** [单区间估计](LengthGrowth/Research/Barrier/README.zh.md)利用切向量和坐标系的旋转抵消，把原来 64 段剖面计算合成一段。仍要核验 13 个多项式残差。剖面在远处逐渐绕向圆，除去整体放大以后，弧长对新时间近似线性增长。新时间与原时间的对数成正比，这正是长度多出对数因子的原因。

**非零转数的低能情形。** 如果某一时刻 $U\le16\pi^2$ 且转数非零，则有[精确的四次根增长](LengthGrowth/OneTurn/README.zh.md)，极限系数为 $2^{1/4}$ 乘以总转角的绝对值。按实际长度缩放并调整弧长参数起点后，曲线[光滑收敛到以原点为圆心的固定圆](LengthGrowth/OneTurn/OneTurnFlow/RoundTheorem.lean)，每一阶导数都一致收敛。

**质心逃逸。** [解析构造](CentroidEscape/Research/Radial/README.zh.md)给出无穷多条两两不相似的转数一初始曲线。利用反射把弧长平均化到半圈，再用半圆面积算回程的横向位移。沿这族解，初始质心距离与 $A^{1/3}$ 的比值趋于显式正常数，其中 $A^2$ 是应力模的最大值。固定一条解，质心距离按 $(1+4t)^{1/4}$ 放大。

[两点法](CentroidEscape/Research/Intrinsic/README.zh.md)只用单位速度曲线的投影满足 $|x(s)-x(t)|\le |s-t|$。只要 $x(0),x(h)\ge m$，在 $[0,h]$ 上用两条直线中较高的一条作下界，在 $[h,L]$ 上只用后一条，得到

$$
\frac{1}{L}\int_0^L x(s)\,ds \ge m-\frac{h^2}{4L}-\frac{(L-h)^2}{2L}.
$$

这一步省去了对整段质心积分的数值跟踪。为证明合适的半段曲线存在，仍需在单个区间上核验多项式。独立的高精度证明使用 72 段，两条证明不预设所构造的解相同。

**解析迁移。** [整圈分离](Migration/Migration/Carrier/WeightedOval/EmbeddedMigration.lean)在上下两条弧上比较同一个精确图解。[正惩罚版本](PenalizedMigration/PenalizedMigration/Carrier/EmbeddedPenalty.lean)对一个有界系数区间使用共同缩放。两个证明都不需要下述数值轨道。

**零转数例子。** 这两个独立的特例共用一条 454 段参考轨道。新的[变系数平方估计](Migration/Research/AdaptiveRate/README.zh.md)把两项局部判据所需的四次方因子降至原来的 86% 以下。具体例子保留原网格。复算零转数例子时还需恢复[固定输入分片](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/b71107ff268b22559f03efbcb6beccc03d5a1253/OpenProblems/Migration/Inputs)。

- [双扭线原稿与形式化的对应](../Lemniscate.lean) · [谱隙核验](LemniscateSpectrum/verification.json)
- [任意转数的长度增长核验](LengthGrowth/Research/AllTurnLimits/verification.json) · [长度上界记录](LengthGrowth/Research/Barrier/verification.json) · [质心两点法核验](CentroidEscape/Research/Intrinsic/verification.json) · [质心高精度核验说明](CentroidEscape/Research/Chords/README.zh.md)
- [迁移核验](Migration/KernelReplay/verification.json) · [自由流复算](Migration/KernelReplay/README.zh.md) · [正惩罚复算](PenalizedMigration/KernelReplay/README.zh.md)
- [解析分类核验](SolitonClassification/Research/Moduli/verification.json) · [第三能级核验](SolitonClassification/Research/Third/verification.json)

## 文献范围

Kemmochi 与 Miura 的[第一篇论文](https://doi.org/10.1016/j.matpur.2024.02.003)和 Miura 的[后续论文](https://doi.org/10.1093/imrn/rnaf148)研究带边界的开放曲线。Andrews 和 Wheeler 的[预印本](https://arxiv.org/abs/2601.21227)构造了无穷多个几何上不同的自相似膨胀解。Novaga 的[预印本](https://arxiv.org/abs/2611.07242)在初始能量 $U\le4\pi^2+8/3$ 下排除自由流整条越线。这里的闭曲线迁移例子不满足该小能量条件。

本页汇总仓库中可查看的定理和核验记录。Lean 检查形式命题及其证明，仍需独立审阅形式化定义与原文的对应关系。
