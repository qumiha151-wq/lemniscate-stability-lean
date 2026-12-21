# 对任意整数转数重建闭合的平面流

[`Winding.Family.physical`](../../PenalizedMigration/Carrier/WindingPhysical.lean)把[上一组的扰动族](../FreeReference/README.zh.md)还原成光滑的纯法向流。只要初始半径为正、初始曲线闭合、实值切线角的一圈增量为 $2\pi n$ 且 $n\in\mathbb Z$，重建的曲线在整个时间区间上都是闭浸入。这里没有假设演化中一直无自交。

## 为什么曲线闭合

实值角度本身可能不周期。[一阶及更高阶导数](../../PenalizedMigration/Carrier/WindingSeam.lean)都是周期函数，因为平移一圈只增加常数。两个去掉均值的原函数也都周期。由 $e^{2\pi i n}=1$，方向和[平面速度](../../PenalizedMigration/Carrier/PlaneVelocity.lean)在一圈两端相同。

因此 $X(t,2\pi)-X(t,0)$ 的时间导数恒为零。初始闭合给出这个差值恒为零，再由空间导数周期推出所有参数点的闭合等式。[`Family.plane_periodic`](../../PenalizedMigration/Carrier/ClosingWinding.lean)包含两端时刻。`Family.same_start` 还证明所有系数下的初始参数化完全相同。

## 回到物理时间

[标架计算](../../PenalizedMigration/Carrier/WindingVelocity.lean)给出法向速度中的曲率和弹性力。[闭区间光滑性](../../PenalizedMigration/Carrier/WindingGeometry.lean)允许用光滑标号流消去切向速度，并还原物理时间。物理惩罚系数为 $\mu(0)/\rho(0)^2$。定理保留每一个中间时刻与原参数的对应关系，便于比较不同系数的解。此处每个系数的终止时刻可以不同。

## 接续证明

[共同物理时刻的双向距离](../CommonClock/README.zh.md)用紧致性比较整个共同存在区间的曲线。

## 复核

在 [PenalizedMigration](../../) 运行 `lake build PenalizedMigration.Carrier.PlaneClosureAudit`。本组 7 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 546 个模块，已有依赖按源码和编译对象的哈希核对后复用。[公理检查](../../PenalizedMigration/Carrier/PlaneClosureAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Winding` 中 205 个声明，其中 160 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
