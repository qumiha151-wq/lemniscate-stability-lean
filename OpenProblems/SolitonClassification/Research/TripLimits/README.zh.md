# 最大应力与归一化长度

[`series_exists`](../../SolitonClassification/Ray/GrowingTrips.lean) 从[闭合解](../ClosedRays/README.zh.md)中选取振荡指标趋于无穷的序列。以下极限对每个这样的序列成立。记文稿中的长度尺度为 $D$，在 Lean 中它是 `z.R^3`，记 $H=\max|S|=A^2$。

| 量 | 极限 | Lean |
|---|---|---|
| $D$ | $+\infty$ | [`radius_cubed`](../../SolitonClassification/Ray/DiameterLength.lean) |
| 出发方向角、回程到达第二反射点的时间 | $0,\ 1/\gamma$ | [`bearing`、`terminal`](../../SolitonClassification/Ray/CentreReturn.lean) |
| $H/D^2$ | $1/(3\gamma)$ | [`peak_ratio`](../../SolitonClassification/Ray/InwardWave.lean) |
| $A/D,\ A$ | $1/\sqrt{3\gamma},\ +\infty$ | [`amplitude`、`large_A`](../../SolitonClassification/Ray/DiameterLength.lean) |
| $L/A$ | $2\sqrt{3\gamma}(1+1/\gamma)$ | [`length_limit`](../../SolitonClassification/Ray/DiameterLength.lean) |

## 为什么最大值也收敛

周期和反射把应力最大点移入第一个半周期。[出发段](../../SolitonClassification/Ray/TravelBounds.lean)上的归一化应力一致趋于零，包含靠近初始点的区间。[回程](../../SolitonClassification/Ray/InwardWave.lean)的应力模一致趋于 $(2t-\gamma t^2)/3$。这条抛物线的最大值给出上界，移动的反射点趋于抛物线顶点，给出相同的下界。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.TripLimitsAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 447 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/TripLimitsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 1196 个声明，其中 842 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
