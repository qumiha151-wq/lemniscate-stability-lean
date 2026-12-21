# 在共同物理时刻比较曲线

[`Winding.Family.stable`](../../PenalizedMigration/Carrier/PhysicalContinuity.lean)以[重建的扰动族](../PlaneClosure/README.zh.md)为输入。设基准解存在到物理时刻 $T_0$，取 $0<T<T_0$。若给定的基准路径与零系数重建相符，则对每个 $\varepsilon>0$，所有充分小的实系数 $\gamma$ 都有相同初始参数化的光滑纯法向解，在整个 $[0,T]$ 上与基准解的像集双向距离至多为 $\varepsilon$。这一定理允许 $\gamma$ 取两种符号。应用于惩罚流时只用非负的一侧。

## 不必估计逆时钟的参数导数

记 $a$ 为初始归一化系数，$t$ 为归一化时间。由正半径 $\rho_a$ 得到[严格递增函数](../../PenalizedMigration/Carrier/ElapsedTime.lean)

$$
 E_a(t)=\int_0^t \rho_a(s)^4\,ds .
$$

[`Family.inverse`](../../PenalizedMigration/Carrier/InverseTiming.lean)证明它和物理时钟互逆。$E_a$ 的终值连续，因此所有充分小的参数都有[共同存在区间](../../PenalizedMigration/Carrier/CommonDuration.lean) $[0,T]$。

在两个闭时间区间与一圈参数的乘积上，考虑开条件

$$
 E_a(t)\ne E_0(u)\quad\text{或}\quad
 |X_a(t,x)-X_0(u,x)|<\varepsilon .
$$

当 $a=0$ 时，时钟值相同就有 $t=u$，所以条件处处成立。[紧致性](../../PenalizedMigration/Carrier/CompactFibres.lean)让条件对足够小的 $a$ [一致成立](../../PenalizedMigration/Carrier/MatchedPositions.lean)。物理时刻相同就只能落入第二项。[恢复原标号](../../PenalizedMigration/Carrier/RelabelDistance.lean)时只需利用周期性和满射性。最后取 $a=\gamma\rho(0)^2$。

下一步需要从自由流的速度方程推出零系数重建与基准解相符。

## 接续证明

[等速自由流的稳定性与迁移](../GaugeStability/README.zh.md)从实际自由流推出零系数时整条曲线和时钟的等式。

## 复核

在 [PenalizedMigration](../../) 运行 `lake build PenalizedMigration.Carrier.CommonClockAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 724 个模块，已有依赖按源码和编译对象的哈希核对后复用。[公理检查](../../PenalizedMigration/Carrier/CommonClockAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Winding` 中 221 个声明，其中 174 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
