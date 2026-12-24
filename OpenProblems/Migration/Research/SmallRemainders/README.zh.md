# 低频余项的衰减

[`small_slices`、`mass_bound`、`flux_bound` 和 `flux_decay`](../../Migration/Carrier/LowMass/SmallRemainders.lean) 把冻结厚度下的质量与通量分解转到真实时间。两项都保留一次时间矩。

低频截断给出 `μ² low ≤ 9 cutoff · slow 0`。质量余项含因子 `upper N`，通量余项含因子 `cutoff N · upper N = N^(−3/100)`。其余成本至多为对数的固定次幂，因此对充分大的 `N`，此处的通量余项算子上界为 `N^(−1/100)`。质量的零均值修正另行处理。

## 接续证明

[参考质量与通量](../ReferenceBalance/README.zh.md)利用截断证明守恒律，恢复两行原方程的精确分解。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LowMass.SmallRemaindersAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 182 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LowMass/SmallRemaindersAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LowMass` 中 25 个声明，其中 18 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
