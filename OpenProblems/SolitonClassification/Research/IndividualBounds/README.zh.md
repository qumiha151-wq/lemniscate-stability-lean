# 从固定弧长起点到半相位的统一估计

[分类索引](../NearMinimum/README.zh.md) · [`Wing.whole`](../../SolitonClassification/NearMinimum/IndividualBounds.lean)

两条曲线的比较需要先控制每一条曲线。设 `x` 是从截面起算的弧长，`r` 是应力幅值的平方根，`F` 是连续提升的相位，`t³ = √2 (F − crest)`。在相位已严格递增的区间上，已知 `x ≤ H r²` 和 `r/4 ≤ F′ ≤ 2r`。

- [振幅](../../SolitonClassification/NearMinimum/StressPhaseBounds.lean)用应力幅值的导数界控制同一区间上较早时刻的应力，再积分得到相位增量的上界。反过来，`(r³)′ ≤ 6 M F′`。若固定起点的数据有界，便可同时控制 `r/t` 和 `t/r`。
- [修正横向量](../../SolitonClassification/NearMinimum/ImpactControl.lean)将导数分成受旋转驱动的项和可积余项。前者的累积由驱动系数乘以弧长控制，后者由 `x⁻²` 的积分控制。
- [单侧波形](../../SolitonClassification/NearMinimum/IndividualBounds.lean)把上述界和实际曲线的相位微分方程合并。只要固定起点满足 `Ready`，从足够大的固定相位到精确半相位就满足 `Whole`。界与整数标号无关。

本步保留了对固定起点的显式条件。它不假设两条曲线之差在长区间上已有任何估计。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.IndividualBoundsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1651 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/IndividualBoundsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 2803 个声明，其中 1951 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
