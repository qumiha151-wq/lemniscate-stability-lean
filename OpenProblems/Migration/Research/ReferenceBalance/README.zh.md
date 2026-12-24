# 固定参考厚度下的守恒律

[`anchor_conservation`、`low_middle`、`low_mass` 和 `low_current`](../../Migration/Carrier/LowMass/ReferenceBalance.lean) 先在固定厚度 `lower N` 处取参考通量 `I₀` 与质量 `H₀`。利用连续截断和空间周期性，直接证明 `∂q I₀ = (∂t + 1/2)H₀`。

再回到真实厚度。此时 `M b + P = H₀ + E`，中间一行右端是 `I₀ + J + F`，其中 `E` 和 `F` 是前一步控制的两项余量。计算参考通量的输出坐标时，必须从约化通量中同时扣除 `F` 和 `dJ₁`。

## 接续证明

[固定均值修正](../MeanCorrection/README.zh.md)用正弦平方消去均值，通过有界周期原函数构造修正通量。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LowMass.ReferenceBalanceAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 183 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LowMass/ReferenceBalanceAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LowMass` 中 58 个声明，其中 40 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
