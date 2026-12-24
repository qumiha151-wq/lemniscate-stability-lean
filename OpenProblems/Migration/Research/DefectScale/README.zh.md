# 相对高度方程的两个误差界

[`Scale.combined`](../../Migration/Carrier/RelativeGraph/DefectScale.lean)给出[相对高度方程](../IntrinsicError/README.zh.md)右边两个误差的定量界。记 `f=hₛ`、`g=hₛₛ`，取 `m≥|k|`，并假设参考图形的四个空间导数满足

`|p|, |q|, |r| ≤ 1`，  `|q|, |r|, |z| ≤ m²`。

则

`|A| + |B| ≤ 126 m² |f| + 22 m |g|`。

实际曲线只要求切向量为单位向量，允许任一方向、竖直切线和较大的曲率。[`Scale.mixed` 与 `Scale.square`](../../Migration/Carrier/RelativeGraph/DefectScale.lean)分别估计混合量和曲率平方的偏差，保留 `g` 前的一次幂。具体常数来自三角不等式，未作最优化。

这一步是逐点估计。时间积分还需沿真实流控制曲率。

## 接续证明

[相对高度和斜率的局部能量界](../HeightCoercivity/README.zh.md)减去一个在整圈上积分为零的全导数，保留二阶和三阶导数的耗散。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.RelativeGraph.DefectScaleAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 25 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/RelativeGraph/DefectScaleAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.RelativeGraph` 中 90 个声明，其中 65 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
