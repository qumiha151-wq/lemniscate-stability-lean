# 相对高度和斜率的局部能量不等式

记 `r` 为相对高度，`f,g,h` 为它沿弧长的前三阶导数。取非负权重 `w=a²`，记 `i=wₛ`、`j=wₛₛ`，局部能量密度为 `D=w(r²+f²)`。[`from_arc`](../../Migration/Carrier/RelativeGraph/HeightCoercivity.lean)把[几何误差界](../DefectScale/README.zh.md)放大到统一尺度 `m`，使 `|A|+|B|≤m²|f|+m|g|`。允许权重的导数在支撑边界附近带有小量 `e`，具体见 `Local`。

[`by_parts`](../../Migration/Carrier/RelativeGraph/HeightCoercivity.lean)把相对高度方程对能量的贡献分成 `bulk` 和全导数。难点是 `bulk` 中出现了正的 `80m²wg²` 项，曲率大时不能直接丢掉。

[`Local.eliminate`](../../Migration/Carrier/RelativeGraph/HeightCoercivity.lean)减去 `80m²(wfg)ₛ`。在一条固定的闭曲线上取统一的 `m`，该项积分为零。展开后用平方配方吸收三阶导数。由此 [`Local.balance`](../../Migration/Carrier/RelativeGraph/HeightCoercivity.lean)得到，对任意 `L≥0`，

`bulk + L(D+|Dₛ|) − 80m²(wfg)ₛ + w(g²+h²)/4`

不超过

`(256m²+38656m⁴+4L+8L²)(w+e²)(r²+f²) + (1/2+80m²)e²g²`。

系数 `L` 留给弧长元和权重随时间的变化。这里验证的是逐点不等式及分部积分所需的代数恒等式。

## 接续证明

[闭曲线整圈的相对高度界](../ClosedHeight/README.zh.md)通过一维积分控制变系数项，再由整圈能量恢复观察点的高度界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.RelativeGraph.HeightCoercivityAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 26 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/RelativeGraph/HeightCoercivityAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.RelativeGraph` 中 123 个声明，其中 86 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
