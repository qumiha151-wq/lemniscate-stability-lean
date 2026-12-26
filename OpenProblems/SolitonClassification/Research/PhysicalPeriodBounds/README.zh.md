# 原始单位下的长度、弯曲能与拐点数

[研究稿](../HighStress/ClosedPeriodRemainders.md) · [余项索引](../Remainders/README.zh.md) · [模型积分](../../SolitonClassification/Remainders/ModelGains.lean) · [原始单位](../../SolitonClassification/Remainders/PhysicalPeriodBounds.lean)

`physical_period_remainders` 合并了研究稿公式 (1) 后的三个推论。一次矩在外侧四分之一区间用对数原函数估计。`logTerm_zero` 给出横向偏移为零时的约定。三次矩用点态切线不等式，再通过正弦的三次多项式求原函数。

下表列出从归一化误差 $\delta^2$ 回到原始单位的换算。

| 量 | 乘数 | 误差阶 |
| --- | --- | --- |
| 周期长度 | $A$ | $A^{-1/3}$ |
| 弯曲能 | $A^3$ | $A^{5/3}$ |
| 变号拐点数 | $A^2$ | $A^{2/3}$ |

长度项的正系数由 `lowerCoeff_pos` 核验。半开区间计数从标记的应力峰值开始，覆盖一个完整闭周期。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Remainders.PhysicalPeriodBoundsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1592 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Remainders/PhysicalPeriodBoundsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Remainders` 中 183 个声明，其中 146 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
