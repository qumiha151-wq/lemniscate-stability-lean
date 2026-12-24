# 有时间导数控制的质量输入

第 4 节的固定输入 `W_s` 来自慢斜率的平方。若直接将它写成 `R(W_s/R)`，在两端会出现很大的 `1/R`。这里改用移位时间导数作为输入。

[`mass_profile`、`free_balance`、`free_equation` 和 `compensation_data`](../../Migration/Carrier/SlowSource/ShiftedMass.lean) 验证以下构造。频域中除以 `1/2 + iξ` 得到质量，取固定的均值修正常数作密度，再对移位时间导数取零均值周期原函数作通量。该通量与密度的范数上界不含截止频率和厚度的倒数。

真实质量权重与正弦平方的差为 `d² cos² q`，对应的修正输入只需乘以 `d(d/R) cos² q`。全部代价仍至多按对数幂增长。

## 接续证明

[纯质量输入的精确求解](../PureMassInverse/README.zh.md)通过四个非零输出坐标和两项补偿得到精确实解。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SlowSource.ShiftedMassAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 190 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SlowSource/ShiftedMassAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SlowSource` 中 58 个声明，其中 38 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
