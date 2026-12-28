# 从正则切片到初末相位迹

[原稿第 2、4 节](../../../Research/PhaseHulls/StrictPhaseHulls.md) · [正则切片](../PhysicalSupport/README.zh.md) · [Lean 源码](../../PhaseHullFlow/PhaseTraces.lean)

`MigrationGeometry.PhaseHulls.choose_ends` 取物理时间仍为零的最后一个时钟值 $a$ 和物理时间已达 $T$ 的第一个时钟值 $b$。`Ends.strict` 给出时钟在 $[a,b]$ 上的严格递增性。

`phase_peak` 通过周期性及相位映射的满射性，确认两种参数下的支撑值相同。`support_ct` 直接取联合连续的位置在一个闭周期上的最大值，得到时钟变量上的连续函数。

`trace_strict` 证明，对于任意固定单位方向，极限曲线的支撑函数在整个 $[a,b]$ 上严格递增。证明先用连续性保留非严格次序，再在两个不同时刻之间插入两个正则切片，应用 `regular_strict`。因此不需要把几乎处处的方程假定在端点也成立。

$[0,a]$ 和 $[b,1]$ 是可能的停钟时段。该定理不对它们声称严格增长。

## 复核

在 [PhaseHulls](../../lakefile.lean) 运行 `lake build PhaseHullFlow.PhaseTracesAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 379 个模块，未变动的依赖按哈希复用。[公理检查](../../PhaseHullFlow/PhaseTracesAudit.lean)覆盖本次导入的 `MigrationGeometry.PhaseHulls` 中 231 个声明，其中 180 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
