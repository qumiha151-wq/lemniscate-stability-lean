# 两条几何上不相似的闭曲线

[`two_shapes`](../../SolitonClassification/Mirror/TwoMarkedShapes.lean) 给出了两条不同几何形状的存在证明。对任意固定正绕数的绝对值 $N$、任意指定的峰值应力下界和 $\delta<t_*^2$，当 $M$ 充分大且与 $N$ 互素时，所得两条曲线都具有镜面对称、恰好 $2M$ 个简单拐点和最短几何周期。归一化应力的最小值超过 $\delta$。即使允许平面反射、任意相似变换和重新参数化，这两个图像仍然不同。

| $M$ | 第一条的标记 | 第二条的标记 | 区分方式 |
| --- | --- | --- | --- |
| 奇 | 高应力，正曲率 | 低应力，正曲率 | 两个标记的应力都靠近同一极值 |
| 偶 | 高应力，正曲率 | 高应力，负曲率 | 高应力端在正向下的曲率符号 |

## 为什么图像相似也能比较标记

从[无参数的图像](../../SolitonClassification/Reflection/ImageRates.lean)出发，相似性给出曲率关系 $k_2(t)=r\eta k_1(s+rt)$，其中 $\eta=\pm1$ 记录平面变换方向。利用[真实转角](../../SolitonClassification/Mirror/RelatedAngles.lean)可以同时追踪参数方向和[正向曲率的符号](../../SolitonClassification/Mirror/MatchOrientation.lean)。第二条曲线的标记必须落在第一条的[两个镜面对称中心](../SupportMarks/README.zh.md)之一，且两点的[归一化应力相同](../../SolitonClassification/Mirror/SimilarMarks.lean)。

当标记处的误差至多为 $(1-t_*^2)/3$ 时，高、低两个应力范围互不相交。故[`Packet.labels`](../../SolitonClassification/Mirror/LabelPairs.lean) 将相似的可能性缩减为原标记或其对侧标记。表中的两种选择[均排除了这两种可能](../../SolitonClassification/Mirror/SeparateChoices.lean)。

这一步给出下界。要证明精确计数，还需要配对构造并排尽其他解。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Mirror.SeparateMarksAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1297 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Mirror/SeparateMarksAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Mirror` 中 404 个声明，其中 304 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
