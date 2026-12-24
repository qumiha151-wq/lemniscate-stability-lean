# 用固定的正弦平方消去均值

令 `C = −(∫₀²π W)/π`。由于 `∫₀²π sin² q dq = π`，`W + sin² q · C` 恰好具有零均值。从 `π/2` 积分可得关于反射中心为奇的周期原函数。若 `|W| ≤ A`，则常数、修正质量和原函数的上界分别为 `2A`、`3A` 和 `24A`。

[`balanced_zero`、`primitive_parity`、`Spatial.lift` 和 `correction_pair`](../../Migration/Carrier/LowMass/MeanCorrection.lean) 把这一计算提升为线性频谱算子。对原函数施加 `∂t + 1/2` 就得到所需的修正通量，空间求导后正好是修正质量的移位时间导数。真实权重中的 `d² cos² q` 将单独计入输入误差。

## 接续证明

[真实质量平衡](../MovingBalance/README.zh.md)验证两行精确等式，只需改动两个具有幂次衰减的输入坐标。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LowMass.MeanCorrectionAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 184 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LowMass/MeanCorrectionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LowMass` 中 103 个声明，其中 74 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
