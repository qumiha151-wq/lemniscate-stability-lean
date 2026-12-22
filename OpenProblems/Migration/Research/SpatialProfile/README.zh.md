# 长时间轨道的高阶空间展开

[`spatial_profile`](../../Migration/Carrier/Terminal/SpatialProfile.lean) 证明[联立求解器](../ExactRelease/README.zh.md)输出的离开轨道具有如下展开。对任意固定空间阶数 $j$，包括时间区间的两个端点，

$$
X(\tau,x)=N b\,Y(s,y)+P(x)\,Z(s,y)+H(\tau,x)+U(\tau,x)+E(\tau,x),
\qquad
\max_{0\le i\le j}\sup_x|\partial_x^i E(\tau,x)|\le C_j/N .
$$

其中 $s=\kappa\tau/N^2$，$y=x/N$，$H$ 是实际离开位移。$U$ 是背景求解器的水平位移，它可以随位置变化。

## 如何保留高阶导数

1. [`cap_spatial`](../../Migration/Carrier/Terminal/SpatialSlices.lean) 用傅里叶权重控制逐阶空间导数。证明只对空间求导，所以可以在闭时间区间上使用。
2. [`translation_order` 与 `translation_difference`](../../Migration/Carrier/Terminal/SharedTranslation.lean) 分别控制 $\partial_x U$ 和两条轨道的水平位移差。后者的零阶界来自时间积分，正阶界来自两条轨道的斜率。
3. `excess_eq` 在每个切片上写出余项，`uniform_position` 控制四个乘子。只有最后一步将系数估计转为逐点导数估计。

取 $j\ge6$，在 $\tau=0$ 代入单周期末态便得到式（12.8）所需的空间余项。

## 接续证明

[指定投影的长时间轨道与式（12.8）](../RealizedProfile/README.zh.md)在同一条解上合并初始简单性、精确方程、指定离开投影和六阶终点展开。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Terminal.SpatialProfileAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 749 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Terminal/SpatialProfileAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Terminal` 中 74 个声明，其中 55 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
