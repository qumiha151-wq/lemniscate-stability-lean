# 实值场与五分量右端项

[`Size.mul`、`field_change` 和 `corrected_fields`](../../Migration/Carrier/FieldAlgebra/RealFields.lean) 把第 4 节的实值公式接到修正闭球定理。

`Size k N ℓ A F` 表示实值场 `F` 有联合连续的时间 Fourier 密度，绝对值由 `A μ^ℓ E_k` 控制。类型零与类型 `ℓ ≤ 2` 相乘只多出一个 `factor k N`。各解分量取实部后的差都以 `‖x−y‖` 为常数，保留自己的权重和空间对称性。

对五个数据分量，分别验证原点的界、球内差分的界和相应对称性，就能唯一确定球内的频谱数据。`compile` 只在闭球外任意延拓，因而无须在那里验证分母的正性。`corrected_fields` 将这个结论和 `CanCorrect` 合用，保留不动点处实值公式的逐点等式。

式 (4.15) 至 (4.17) 的具体估计仍须验证。

## 接续证明

[平方根与倒数](../RealCalculus/README.zh.md)将 Fourier 密度归一化，在完备空间中解两个代数不动点方程，得到明确的正性条件和差分常数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.FieldAlgebra.RealFieldsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 194 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/FieldAlgebra/RealFieldsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.FieldAlgebra` 中 56 个声明，其中 39 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
