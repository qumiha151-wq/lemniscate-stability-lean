# 低频近似右逆

[`low_records`、`all_channels` 和 `lower_operators`](../../Migration/Carrier/LowMass/LowSolutionOperator.lean) 将低频构造封装成一对有界复线性算子。对固定 `k ≥ 2`、`J ≥ k + 55` 和满足厚度控制的参数族，在 `N` 充分大时：

- 解算子 `T₋` 从五类输入到十一项归一化输出，范数至多为 `C(1 + log N)^j`。
- 误差算子 `E₋` 从五类输入回到相同的五类输入，范数至多为 `N^(−1/100)`。
- 对每个输入，所有输出同时重建同一个空间状态，方程右端恰为低频截断加上 `E₋` 所产生的输入。

与[高频定理](../HighSolutionOperator/README.zh.md)使用的空间相同。合并时只需在公共输入空间上求逆。

## 接续证明

[时变方程的精确右逆](../ExactRightInverse/README.zh.md)合并两个频段，在五分量输入空间求逆，得到统一对数幂估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LowMass.LowSolutionOperatorAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 187 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LowMass/LowSolutionOperatorAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LowMass` 中 251 个声明，其中 182 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
