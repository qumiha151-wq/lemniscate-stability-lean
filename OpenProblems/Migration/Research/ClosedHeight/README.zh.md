# 从逐点不等式到整圈高度界

设闭曲线长 `l≥1`，沿弧长的相对高度为 `r`，取 `f=rₛ` 和非负权重 `w=a²`。记 `D=w(r²+f²)`。

## 用一个整圈积分控制变系数项

[`local_primitive`](../../Migration/Carrier/RelativeGraph/WholePeriod.lean)把[局部能量估计](../HeightCoercivity/README.zh.md)中的全导数收进同一个原函数。它只要求合并后的三阶通量可微。[`periodic_bound`](../../Migration/Carrier/RelativeGraph/WholePeriod.lean)允许这个原函数的导数不连续。

[`unit_control` 和 `period_estimate`](../../Migration/Carrier/RelativeGraph/WholePeriod.lean)利用整圈长度至少为一，证明任一点的 `D` 不超过 `∫(D+|Dₛ|)`。若非负代价密度 `V` 满足 `∫V≤L`，就有 `∫VD≤L∫(D+|Dₛ|)`。因此只需控制 `V` 的积分。

## 对闭曲线切片的结论

[`SectionData.Regular.integrated`](../../Migration/Carrier/RelativeGraph/ClosedHeight.lean)把上述估计应用于相对高度方程。权重、相关导数和边界余量都为零处无需曲率上界。在其余部分，假设给定曲率尺度 `m`、权重导数界和空间方程，结论为

`∫evolution ≤ (256m²+38656m⁴+4L+8L²) ∫D + ∫remainder`。

[`SectionData.Regular.at_center`](../../Migration/Carrier/RelativeGraph/ClosedHeight.lean)在 `a=1` 处给出 `r²≤4∫D+∫e²r²`，其中 `e` 是截断边界允许的小量。以上是单个时间切片的结论。沿运动积分还需要验证时间微分公式并控制系数。

## 接续证明

[相对高度的时间估计](../TransportedHeight/README.zh.md)证明切向速度只产生周期通量，进而用时间积分控制相对高度能量。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.RelativeGraph.ClosedHeightAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 28 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/RelativeGraph/ClosedHeightAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.RelativeGraph` 中 231 个声明，其中 147 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
