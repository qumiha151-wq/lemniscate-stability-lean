# 非周期切线角的微分方程与物理系数

本组从[含转角增量的频谱方程](../WindingFlow/README.zh.md)出发，推导角度满足的逐点微分方程。反方向还要用自由轨道提供一个初始频谱解。

## 一阶导数和高阶导数

令 $\theta=mx+f$，其中 $f$ 的周期是 $2\pi$。[一阶导数](../../PenalizedMigration/Carrier/LiftedAngle.lean)为 $K=m+f_x$，二阶和四阶导数与 $f$ 的相同。计算 $K^2$ 和应力 $\sigma=\theta_{xx}^2-K^4/2$ 时必须保留 $m$。对任意原函数加上常数会改变切向速度，因此还要核对取零平均值的步骤。[应力](../../PenalizedMigration/Carrier/LiftedStress.lean)和[惩罚项](../../PenalizedMigration/Carrier/LiftedNonlinearity.lean)的两个原函数均已核验。

## 两个时间导数

记 $D=\langle\sigma\rangle+\mu\langle K^2\rangle$，$\mathcal D$ 表示去掉常数模后取零均值原函数。[`Winding.Solution.lifted`](../../PenalizedMigration/Carrier/WindingEvolution.lean)从积分方程证明，在归一化时间区间的内部有

$$
 \theta_t=-\theta_{xxxx}-\tfrac52 K^2\theta_{xx}
   +K\mathcal D\sigma+\mu(\theta_{xx}+K\mathcal D(K^2)),
 \qquad \mu_t=-2\mu D .
$$

[标量方程](../../PenalizedMigration/Carrier/LiftedAverages.lean)来自零频系数。[角度方程](../../PenalizedMigration/Carrier/LiftedRate.lean)使用从积分方程获得的四阶导数，再取实部。

对于同一初始曲线，[解族](../../PenalizedMigration/Carrier/AffineFamily.lean)的角度增量始终恰为 $2\pi m$。[各阶时间和空间导数](../../PenalizedMigration/Carrier/AffineJets.lean)在闭时间区间上具有所需的连续性。由 $\rho_t=-\rho D$，[`Winding.Family.conserved`](../../PenalizedMigration/Carrier/AffineRadius.lean)在两端也成立

$$
 \mu(t)=\frac{\mu(0)}{\rho(0)^2}\rho(t)^2 .
$$

这保证重建过程中的物理惩罚系数是常数。还需处理原始自由流的输入和物理曲线的重建。

## 接续证明

[从等速自由流到频谱解](../FreeReference/README.zh.md)证明角度增量守恒，原有轨道给出频谱扰动的基准解。

## 复核

在 [PenalizedMigration](../../) 运行 `lake build PenalizedMigration.Carrier.WindingRatesAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 522 个模块，已有依赖按源码和编译对象的哈希核对后复用。[公理检查](../../PenalizedMigration/Carrier/WindingRatesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Winding` 中 102 个声明，其中 82 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
