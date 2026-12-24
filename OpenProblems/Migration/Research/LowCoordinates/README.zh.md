# 从五类输入到约化解

[`feed_bound`、`piece_bound` 和 `ground_data`](../../Migration/Carrier/LowHeight/LowCoordinates.lean) 从连续截断后的五类输入出发，给出约化解各个分量的频谱控制。常数损失来自截断区间上 `1 + |ξ|/cutoff N ≤ 3`。

密度、零点值、缩放零点值、电流和商均有精确的时域重建公式。其中商的两个分量满足 `Q₀ + R Q₁ = R² r`，可以直接代回高度方程。

## 接续证明

[高度方程的固定分母](../DrivenResponse/README.zh.md)将变化的比值纳入乘法算子，解周期方程并得到高度与斜率的频谱上界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LowHeight.LowCoordinatesAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 179 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LowHeight/LowCoordinatesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LowHeight` 中 177 个声明，其中 128 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
