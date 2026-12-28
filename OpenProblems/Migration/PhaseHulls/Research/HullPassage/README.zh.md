# 从极限支撑函数回到原曲线

[原稿第 6 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [原坐标中的判据](../../PhaseHullFlow/HullCriterion.lean) · [紧性和极限](../../PhaseHullFlow/HullPassage.lean)

`Disk.hull` 是原曲线像的闭凸包。`Disk.common` 要求同一个圆心适用于整个闭时间段。`Disk.margin` 表示较早的闭凸包与半径 $rK$ 的闭圆盘作 Minkowski 和后仍包含在较晚的闭凸包中。`Disk.of_disk` 和 `Disk.of_gap` 用严格分离定理把这些要求化为单位方向上的支撑值不等式，并还原平移和尺度。

`Disk.support_uniform` 对每个误差选取一个下标，同时适用于全部时钟值和全部单位方向。与[停钟区间上的比较](../StoppedSupport/README.zh.md)合用，给出以下结论。

- `Disk.transfer_disk` 证明，若初端相位支撑值容纳半径 $2r$ 的圆盘，则子列上充分大的原曲线有半径 $rK$ 的共同圆盘。
- `Disk.transfer_gap` 排除一列物理时间差始终至少为 $\delta>0$，但趋于零的归一化裕量仍处处失败。较早时刻可以统一离开零，也可以在初始代价趋于零时取到零。取子列时同时保留两个时钟值和单位方向，`Disk.moving_time` 与 `Disk.moving_height` 允许三者一起变化。

前一项仍需要初端相位宽度的证明。后一项的前提是已抽取实际流的共同相位子列。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.HullPassageAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 389 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/HullPassageAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 541 个声明，其中 413 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
