# 沿闭曲线比较高度，无需把它拆成两张图

取弧长 `s`，单位切向量 `(c,d)`，法向量 `(−d,c)`，带符号曲率 `k`。让 `V(t,x)` 满足自由弹性流的图形方程，记它在实际横坐标处的一至四阶导数为 `p,q,r,z`。比较量是 `h=Y−V(t,X)`。

## 只在实际曲线上求导

[`Along.slope` 和 `Along.curvature`](../../Migration/Carrier/RelativeGraph/IntrinsicError.lean)给出

`hₛ = d−pc = f`，  `hₛₛ = (c+pd)k−qc² = g`。

令 `J=4pq²/(1+p²)²`，并写 `v` 为切向速度。[`Along.divergence` 和 `Along.height_law`](../../Migration/Carrier/RelativeGraph/IntrinsicError.lean)证明

`hₜ−v hₛ = −∂ₛ(hₛₛₛ−A)+B`，

其中 `A=4qcdk−3fk²/2−Jc`，`B=q(d²−3c²/2)k²+2rc²dk−zc⁴+Jₓc²−Jdk−Vₜ`。这两个误差都不含曲率导数。

## 误差为何在两种朝向下同时消失

[`tangent_factor`、`mixed_factor` 和 `square_factor`](../../Migration/Carrier/RelativeGraph/IntrinsicError.lean)把 `c²`、`dk`、`k²` 与对应图形量的差写成含 `f` 或 `g` 的项。[`graph_match`](../../Migration/Carrier/RelativeGraph/IntrinsicError.lean)直接用图形速度消去其余项。因此 [`coincidence`](../../Migration/Carrier/RelativeGraph/IntrinsicError.lean)证明 `f=g=0` 时 `A=B=0`。

这些式子只用 `c²+d²=1`，没有除以 `c`。它们对两种定向以及竖直切线都成立。后续还要控制误差的大小和随时间的积累。

## 接续证明

[相对高度的逐点误差界](../DefectScale/README.zh.md)分别估计两个余项，再把总误差控制在相对高度的一阶和二阶导数上。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.RelativeGraph.IntrinsicErrorAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 24 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/RelativeGraph/IntrinsicErrorAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.RelativeGraph` 中 58 个声明，其中 39 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
