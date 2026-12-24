# 高度方程只需固定一个分母

[`height_forcing`、`driven_data` 和 `response`](../../Migration/Carrier/LowHeight/DrivenResponse.lean) 处理高度方程右端 `G + 2dr`。由 `Q₀ + R Q₁ = R²r`，将两类输入分别改成 `Gᵢ + 2(d/R)Qᵢ` 即可。再把第一项中的 `1/R` 写成 `(1/R₋)(R₋/R)`，其中 `R₋ = |sin q| + lower N`。

只有 `1/R₋` 留在周期方程的奇性估计中。其余比值均通过线性乘法规则处理，时域等式精确成立。高度和斜率分别保留 `slow 0 / μ` 和 `slow 0` 的频谱上界，常数至多按对数的固定次幂增长。

## 接续证明

[高度的时空导数](../HeightEquation/README.zh.md)验证两个空间导数、时间导数、反射对称性和二阶导数的分解。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LowHeight.DrivenResponseAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 180 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LowHeight/DrivenResponseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LowHeight` 中 208 个声明，其中 149 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
