# 从光滑自由流得到固定转数的扰动族

[`Winding.Gauge.deform`](../../PenalizedMigration/Carrier/GaugedReference.lean)适用于任意转数。在一个区间上给定光滑闭浸入自由流，参数周期为 $2\pi$，每个时刻等速，切向速度平均值为零。任取区间中的两个时刻 $a<b$，得到归一化时间长度 $h>0$、整数 $n$ 和[上一组所用的角度与系数族](../WindingRates/README.zh.md)。参数为零时还原自由流的切线角。

## 角度增量

[切线角的实值提升](../../PenalizedMigration/Carrier/MaterialLift.lean)从同一个基点连续选取。[`Gauge.integer` 和 `Gauge.conserve`](../../PenalizedMigration/Carrier/IntegralWinding.lean)证明

$$
\theta(t,x+2\pi)-\theta(t,x)=2\pi n,\qquad
n=\frac{1}{2\pi}\int\kappa\,ds\in\mathbb Z .
$$

整数性来自单位切线的周期性，守恒性来自时间连续性。[等速条件与切向速度零均值](../../PenalizedMigration/Carrier/MeanZeroGauge.lean)唯一确定应力原函数中的加法常数。[时间变换](../../PenalizedMigration/Carrier/ReferenceClock.lean)满足 $c(0)=a,\ c(h)=b,\ c'=\rho(c)^4$，其中 $\rho$ 是长度除以 $2\pi$。

## 从逐点方程回到频谱方程

从实值角中减去 $nx$。[周期余项](../../PenalizedMigration/Carrier/AngularReference.lean)的[傅里叶系数](../../PenalizedMigration/Carrier/ReferenceModes.lean)逐项满足微分方程。[积分因子](../../PenalizedMigration/Carrier/ModalIntegral.lean)把它转成[频谱积分方程](../../PenalizedMigration/Carrier/ReferenceSpectrum.lean)，于是可以使用[参数扰动定理](../../PenalizedMigration/Carrier/FreeAngularInput.lean)。这一步给出角度和系数。平面位置的闭合以及不同系数共用物理时刻还需另证。

## 接续证明

[任意整数转数的平面重建](../PlaneClosure/README.zh.md)验证曲线闭合、消去切向速度和恢复物理时间。

## 复核

在 [PenalizedMigration](../../) 运行 `lake build PenalizedMigration.Carrier.FreeReferenceAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 532 个模块，已有依赖按源码和编译对象的哈希核对后复用。[公理检查](../../PenalizedMigration/Carrier/FreeReferenceAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Winding` 中 182 个声明，其中 137 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
