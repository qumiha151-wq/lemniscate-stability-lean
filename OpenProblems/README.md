# 平面闭曲线的自由弹性流

这里按 [Miura 与 Wheeler 论文第 1.2 节](https://arxiv.org/html/2404.12619v3#S1.SS2) 的问题整理证明。曲线允许自交。表中每一行都列出对应的 Lean 定理，两个迁移问题分开核验。

[四页总览 PDF](Results.zh.pdf) · [主要结论](Results.zh.md) · [论文目录](Topics.zh.md) · [最终清单](Completion.zh.md) · [核验目录](Verification.zh.md) · [全库报告](Audit/README.zh.md)

## 六个问题

| 问题 | 结论 | Lean 证明 |
| --- | --- | --- |
| 伯努利双扭线是否局部稳定？ | 是。有限重覆盖也成立，另有谱隙的渐近公式。 | [稳定性](../Lemniscate/LemniscateStability.lean) · [谱隙](LemniscateSpectrum/LemniscateSpectrum/Theorem.lean) |
| 闭合自相似解怎样分类？ | 每个相似类有唯一的参数表示。固定能量后只需有限个参数块，每块至多三个自由参数。 | [分类](SolitonClassification/SolitonClassification/Moduli/Theorem.lean) · [参数条件](SolitonClassification/SolitonClassification/ArcCriterion.lean) · [高应力下的三种镜面对称形状](SolitonClassification/Research/ThreeShapes/README.zh.md) |
| 长度能超过时间的四次根量级吗？ | 能。任取整数转数，均有光滑解在每个时刻恰有六个简单拐点，且 $L(t)\sim c\,t^{1/4}\log t$，可取同一个 $c>0$。 | [联合定理](LengthGrowth/LengthGrowth/TwoEnds/AllTurnLimits.lean) · [六个拐点与圆周极限](LengthGrowth/Research/AllTurnLimits/README.zh.md) |
| 弧长质心能逃向无穷远吗？ | 能。无穷多条互不相似的转数一初始曲线给出质心横坐标 $c(1+4t)^{1/4}$，其中 $c>0$。 | [解析构造](CentroidEscape/Research/Radial/README.zh.md) · [两点法](CentroidEscape/CentroidEscape/Intrinsic/Solution.lean) · [高精度界](CentroidEscape/CentroidEscape/ShortSolution.lean) |
| 自由流能从直线上方整体移到下方吗？ | 能。可指定任意正初始长度和任意大的越线间隔，初始曲线无自交。 | [解析证明](Migration/Research/EmbeddedMigration/README.zh.md) · [主定理](Migration/Migration/Carrier/WeightedOval/EmbeddedMigration.lean) |
| 加上正长度惩罚后还能迁移吗？ | 能。对任意有界的非负系数区间，可共用初始简单曲线和观察时刻，间隔与初始长度之比可任意大。 | [正惩罚证明](PenalizedMigration/Research/EmbeddedPenalty/README.zh.md) · [主定理](PenalizedMigration/PenalizedMigration/Carrier/EmbeddedPenalty.lean) |

## 证明思路

- **自相似解**　[用五个数记录一条闭曲线](SolitonClassification/Research/Analytic/README.zh.md)，再利用[能量恒等式](SolitonClassification/Research/Moduli/README.zh.md)控制长度。圆和双扭线是[前两个能级](SolitonClassification/Research/Minimum/README.zh.md)，双扭线之上有[严格能隙](SolitonClassification/Research/Third/README.zh.md)。[转数为零的旋转膨胀解](SolitonClassification/Research/RotatingExpanders/README.zh.md)可实现每个充分大的偶数拐点数。
- **长度和质心**　[反复绕圈](LengthGrowth/Research/Winding/README.zh.md)解释长度为何多出一个对数。[两个位置观测](CentroidEscape/Research/Intrinsic/README.zh.md)就能证明质心偏离膨胀中心。这两个例子可以是不同的曲线。
- **整体迁移**　[初始简单曲线的解析证明](Migration/Research/EmbeddedMigration/README.zh.md)用同一个周期图解比较上下两条弧。另有零转数的[自由流](Migration/KernelReplay/README.zh.md)和[正惩罚流](PenalizedMigration/KernelReplay/README.zh.md)例子，共用一条经过 454 段核验的参考轨道。

## 相位、凸包与旋转参数

[相位与长度恢复](LengthGrowth/Research/ActualRecovery/README.zh.md)讨论整条曲线快速振荡时的极限。[应力可以为零的情形](LengthGrowth/Research/ZeroConclusion/README.zh.md)另需一个耗散条件。[共同圆盘与严格包含](Migration/PhaseHulls/README.zh.md)给出有限频率的凸包结论。[旋转参数](SolitonClassification/Research/PitchSpectrum/README.zh.md)区分单一分支与全部非圆解。

## 怎样理解核验范围

分类覆盖全部能量，尚未逐一列出高能形状。两个迁移问题分别核验。自由流可指定任意正初始长度和[非零转数](Migration/Research/FreeMigration/README.zh.md)。固定正惩罚系数时，解析证明允许指定充分小的正初始长度。详见[核验范围](Verification.zh.md)。

[原证明与双扭线文稿的对应](../Lemniscate.lean) · [总览源码](Results.zh.tex) · [文稿遗漏核查](Audit/Scope.zh.md) · [已有文献](Results.zh.md#文献范围) · [历史记录](Topics.zh.md#历史记录)
