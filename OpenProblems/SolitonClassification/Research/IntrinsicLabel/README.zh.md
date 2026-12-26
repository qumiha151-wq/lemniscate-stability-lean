# 标号与参数方向无关

[分类索引](../NearMinimum/README.zh.md) · [中心标记](../../SolitonClassification/NearMinimum/IntrinsicOrigin.lean) · [标号不变性](../../SolitonClassification/NearMinimum/IntrinsicLabel.lean)

`Radial.Intrinsic.invariant` 证明两条满足 `Ready` 且图像相似的曲线，若用同一截面高度读数，振荡段上的曲率零点数必相等。相似允许平移、缩放和反射，也允许弧长反向。

1. 单位生成元使弧长变化的斜率绝对值为一。最小正周期因此相同。
2. 初始标记的选取曾用到最大应力点。为消去这一选择，`unique` 证明在近极小序列上，伴随分量 $G=0$ 且 $|k|,|k'|,|F|\le1$ 的位置最终都给出相同的平移后初值轨道。证明先把该点移入一个周期，再由位置和应力上界把它定位到中心区。
3. 把一条曲线的中心标记拉回另一条后，反射仅改变截面坐标的符号，弧长反向交换左右首次截面。正向时平移给出零点集的双射，反向时还要反转区间并补移一个周期。两端均不计入。

这一结论只比较[振荡段上的计数](../WaveRepresentatives/README.zh.md)，不要求两个带符号读数相等。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.IntrinsicLabelAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1674 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/IntrinsicLabelAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 3418 个声明，其中 2389 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
