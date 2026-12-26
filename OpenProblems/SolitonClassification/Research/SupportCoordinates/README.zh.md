# 允许任取起点的慢时钟

[余项索引](../Remainders/README.zh.md) · [慢时钟](../../SolitonClassification/Remainders/SupportClock.lean) · [校正项](../../SolitonClassification/Remainders/SupportCorrections.lean) · [定向与起点](../../SolitonClassification/Remainders/SupportCoordinates.lean)

半径证明要分别从最大应力和大半径点出发。`place` 允许把任意支撑点放在指定的角参数处，并选择时间方向。`Placed.start_size` 与 `Placed.start_radius` 给出相应的初始模长。换向时位置变量随方向改变符号，应力变量保持不变。

在应力高于截断值的区间内，`Lifted.adjusted_U` 和 `Lifted.adjusted_V` 对同一组谐波校正求导。`Enclosure.costs` 分开估计校正大小和导数余项，保留位置与应力的不同幂次。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Remainders.SupportCoordinatesAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1598 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Remainders/SupportCoordinatesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Remainders` 中 477 个声明，其中 364 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
