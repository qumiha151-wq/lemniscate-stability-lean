# 闭周期的三条统一估计

[余项索引](../Remainders/README.zh.md) · [相位误差](../../SolitonClassification/Remainders/PeakPhaseError.lean) · [合并定理](../../SolitonClassification/Remainders/ClosedPeriodBounds.lean)

主定理 `closed_period_remainders` 同时给出长度、弯曲能和变号拐点数的下界。固定的常数适用于所有充分大的最大应力，任取峰值作为起点。`moment` 是完整的对称积分，横向参数取绝对值。计数的系数是 `kappaStar`。

相位误差在换元前可能达到一阶。`clock_weight` 把换元的速度一并保留，乘积的误差为二阶。`count_clock` 在同一条弧上连续选取相位并计数，用半开区间避免端点重复。`Lap.half_count` 把弧上的计数放回闭周期。最后，`ideal_sq` 精确计算模型的二次矩。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Remainders.ClosedPeriodBoundsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1590 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Remainders/ClosedPeriodBoundsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Remainders` 中 156 个声明，其中 123 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
