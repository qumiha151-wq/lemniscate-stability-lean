# 精确解的位置、平移与切向误差

[`physical_profile`](../../Migration/Carrier/Orbit/PhysicalProfile.lean) 给出[精确背景解](../ExactBackground/README.zh.md)在原坐标中的估计。记 $b$ 为驻波的平均水平速度，$t=\kappa\tau/n^2$，$a=x/n$，$Z=Y_a$，$P'=T-b$。假设 $Y$ 光滑、正则、周期闭合，满足相位方程，并在时间上有稍大的正则定义区间。

对所有充分大的正整数 $n$，存在精确法向演化 $X$、水平位移 $U$ 和与 $n$ 无关的常数 $F$，使得

$$
\begin{aligned}
 |X-nbY(a,t)| &\le F,\\
 |X-nbY(a,t)-P(x)Z(a,t)-U| &\le F/n,\\
 |U| &\le F,\qquad |U_x|\le F/n,\\
 |X_x-Z(a,t)T(x)| &\le F/n.
\end{aligned}
$$

最后一个估计和演化方程在开时间区间成立，前三行在闭区间成立。因此按 $1/(nb)$ 缩放后，位置误差至多 $F/(nb)$。切向估计保留快速振荡的 $T(x)$。

## 为什么要保留平移

[`slow_mass`](../../Migration/Carrier/Orbit/BoundedTranslation.lean) 把 $O(n^{-2})$ 的输入乘上长度为 $O(n^2)$ 的时间区间。再用右逆从时间积分到峰值的估计控制整个 $U$，包括空间常数项。正阶导数则用逐时估计。

[`actual_position`](../../Migration/Carrier/Orbit/ActualProfile.lean) 控制保留 $U$ 后的位置余项。[`change_size`](../../Migration/Carrier/Orbit/CommonPlacement.lean) 先对两个强迫取差，再估计位移差的峰值。这样在给定满足联合估计的附加层时，`tracking` 允许两支解共用同一个 $U$，两式中分别加回附加层及其导数。

本页没有假设水平位移的平均值为零，也没有重新选取随时间变化的原点。实际离开驻波所需的附加层还须单独构造。

## 接续证明

[初始简单性和长度极限](../HistoryGeometry/README.zh.md)把精确背景解接到周期上的弦长下界和初始长度公式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Orbit.PhysicalProfileAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 611 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Orbit/PhysicalProfileAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Orbit` 中 360 个声明，其中 267 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
