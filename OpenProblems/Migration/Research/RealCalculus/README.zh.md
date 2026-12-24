# 平方根与倒数的实值 Fourier 估计

[`fixed`、`Size.sqrt`、`Size.root_change` 和 `Size.recip_change`](../../Migration/Carrier/FieldAlgebra/RealCalculus.lean) 用两个代数方程处理 (4.14) 中的非线性函数。记 `L = factor k N`，设实值场 `F,G` 的类型零常数至多为 `A`，差的常数至多为 `B`。

| 映射 | 条件 | 输出常数 | 差的常数 |
| --- | --- | --- | --- |
| `√(1+2F)−1` | `LA ≤ 1/4` | `2A` | `2B` |
| `(1+F)⁻¹−1` | `LA ≤ 1/2` | `2A` | `4B` |

将 Fourier 密度除以正权重，得到有界连续函数空间中的元素。取逆变换的实部不增加所需的界。反过来，密度唯一性给出差的范数估计，故可在这个完备空间上使用压缩映射定理。

平方根对应 `r = F−r²/2`，逐点估计保证 `1+r>0`。差分只需除以 `1+(r_F+r_G)/2`。倒数对应 `r = −F−Fr`。常数项始终单独处理，避免假设时间常数有可积的 Fourier 密度。

## 接续证明

[移动几何权重](../MovingWeights/README.zh.md)平移对数厚度，证明实际热延拓的倒数只耗费一个 1/e，并统一控制 R²/M 等乘子。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.FieldAlgebra.RealCalculusAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 195 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/FieldAlgebra/RealCalculusAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.FieldAlgebra` 中 91 个声明，其中 66 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
