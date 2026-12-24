# 从高度函数检验中段和端部的曲率

设曲线为 `γ(q)=N(cos q,f(q))`。[`Height.curvature_eq` 和 `Height.density`](../../Migration/Carrier/WeightedOval/TipGeometry.lean)直接计算曲率及带弧长因子的弯曲能量密度。下面两种估计分别给出[初始积分判据](../WeightedIntegrals/README.zh.md)中的中段和端部条件。

## 中段

[`Height.middle`](../../Migration/Carrier/WeightedOval/TipGeometry.lean)只需 `|f′|≤|sin q|`、`1+|f″|≤aN|sin q|²` 及 `0≤a`、`a²≤δ²³`。这些条件允许中段一直延伸到离端点很近的地方。

## 两端

[`close_turn`](../../Migration/Carrier/WeightedOval/TipGeometry.lean)给出一个正弦零点 `t` 使 `|q−t|≤2|sin q|`。在零点处，奇频带中各项的导数同向，绝对值之和有显式下界。用二阶导数界移回 `q` 就能控制速度的分母。

[`start_tail`](../../Migration/Carrier/WeightedOval/TipGeometry.lean)把这一估计用于实际初值中的奇频带和非线性修正之和 `g`。[`Height.constant_cap`](../../Migration/Carrier/WeightedOval/TipGeometry.lean)处理 `f−g` 局部常数的情形。若端部高度至少为 `U`，且 `δ⁴U≥2`、`δ³⁰U³Nd²≥15552·12⁷`，便得到端部条件。这里 `d` 是奇频带导数的尺度。

## 接续证明

[时间与抬升](../InitialScales/README.zh.md)验证幂次余量及整个周期内的抬升导数界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WeightedOval.TipGeometryAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1594 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WeightedOval/TipGeometryAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WeightedOval` 中 129 个声明，其中 92 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
