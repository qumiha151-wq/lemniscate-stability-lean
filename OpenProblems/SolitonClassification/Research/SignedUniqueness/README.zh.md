# 固定两端符号和零点数后的唯一性

[分类索引](../NearMinimum/README.zh.md) · [`Radial.Sheet.unique`](../../SolitonClassification/NearMinimum/SignedUniqueness.lean)

取两列满足 `Sheet` 的单位生成元闭曲线，使用同一充分小的截面、同一对出发符号和相同的逐项振荡段零点数。则从某项起，生成元的实部和旋转系数逐项相同，标记点处的四个初始量也相同。因而弧长参数平移、绕中心旋转后，两条曲线的位置与切向在整个实轴上逐点一致。

## 证明如何合拢

1. [相位的逆函数](../../SolitonClassification/NearMinimum/PhaseHittingTimes.lean)。统一的相位速度下界给出逆函数的 Lipschitz 界。即使正则区间从不同弧长开始，固定充分大相位的两个取值点也落在共同的有界区间，弧长差和归一化弧长差均趋于零。
2. [五个入口极限](../../SolitonClassification/NearMinimum/SamePhaseEntry.lean)。用移动端点处的光滑性处理振幅的三次方、两个力分量和修正横向量。切向转角中的共同原函数在作差时抵消。
3. [实际曲线的唯一性](../../SolitonClassification/NearMinimum/SignedUniqueness.lean)。将入口极限、长区间估计、半相位处的精确匹配同时代入刚性命题，排除非平凡的四参数响应。余下的可能性就是逐项精确全等。

这一定理的量词是两列曲线最终一致。符号和整数标号均固定配对。是否有相应的曲线以及如何从无标记曲线读出标号是分类中的另两个步骤。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.SignedUniquenessAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1657 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/SignedUniquenessAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 2919 个声明，其中 2031 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
