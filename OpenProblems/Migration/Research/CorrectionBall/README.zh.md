# 正则修正的闭球定理

[`room`、`unique_solution` 和 `correction_at_scale`](../../Migration/Carrier/RegularCorrection/CorrectionBall.lean) 在第 4 节的实际厚度和固定质量下验证不动点推导。取 `λ = N^(−κ)`，`e = λ^(7/2)/N`，闭球半径 `r = e λ^(1/4)`。

对固定 `0 < κ ≤ 1/10000`，只需为五分量非线性输入映射 `f` 证明下列两个估计，其中 `B` 至多为对数幂。

| 量 | 所需上界 |
| --- | --- |
| `‖f(0)‖` | `B λ⁴ / N` |
| 闭球上的 Lipschitz 常数 | `B(λ + λ^(1/4))` |

此时先用实值右逆再加上固定质量解得到的映射，在充分大的 `N` 上压缩比至多为一半。球内不动点恢复同一个实值空间状态和全部三行方程。唯一性属于这个选定的迭代映射。

本定理保留上述两个估计为前提。把式 (4.15) 至 (4.17) 的实际输入代入，还须逐项验证。

## 接续证明

[实值场的乘积与五分量编码](../RealFields/README.zh.md)证明带权乘积、解分量的差分界和右端项的唯一编码，并将闭球内的实值估计接到不动点定理。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.RegularCorrection.CorrectionBallAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 193 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/RegularCorrection/CorrectionBallAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.RegularCorrection` 中 59 个声明，其中 39 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
