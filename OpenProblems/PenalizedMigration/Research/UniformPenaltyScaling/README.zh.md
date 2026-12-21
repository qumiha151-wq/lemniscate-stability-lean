# 同一条初始曲线适用于整个系数区间

[`Penalty.uniform_penalty`](../../PenalizedMigration/Carrier/UniformPenalty.lean)是一个条件定理。假设有初始无自交的光滑自由流，在 $T$ 时刻实现了严格间隔 $g_v(X,Y)>B L(X)$，其中 $Y$ 是自由流的终止曲线，$B\ge0$。还需如下的小系数比较结论。

给定任意 $\varepsilon>0$，对所有充分小的 $\gamma\ge0$，都有从同一 $X$ 出发、存在到同一 $T$ 的光滑惩罚流，且其终止曲线的每一点距 $Y$ 上某点至多为 $\varepsilon$。[这个假设](../../PenalizedMigration/Carrier/PenaltyMargin.lean)允许单独选择每个系数的解，[重新参数化后的终止估计](../../PenalizedMigration/Carrier/TerminalComparison.lean)就足够。在自由流的内部闭区间上，[后续证明](../FreeToPenalty/README.zh.md)已给出小系数解与比较估计，并证明严格迁移可以先把两个观察时刻稍向内移。

## 方程与量词

[`Penalty.physical_iff`](../../PenalizedMigration/Carrier/PenaltyEquation.lean)将方程与项目原有的[`Charge.Physical`](../../PenalizedMigration/ChargeMotion.lean)双向对应。若原流的系数是 $c^2\gamma$，将位置乘 $c>0$、时间乘 $c^4$，再作共同的旋转和平移，就得到系数为 $\gamma$ 的流。等式的关键是

$$
 c^{-3}(-F+c^2\gamma k)=-c^{-3}F+\gamma c^{-1}k.
$$

选定任意有限 $\Gamma\ge0$。小系数比较先在 $[0,\delta]$ 上给出同一条分隔线和同一个严格余量。只要 $c^2\Gamma\le\delta$，[同一次变换](../../PenalizedMigration/Carrier/CoefficientTransfer.lean)就适用于整个区间。

[`Penalty.Crossing`](../../PenalizedMigration/Carrier/UniformPenalty.lean)先固定时刻 $T_*>0$、余量 $a>0$ 和光滑无自交的初始曲线 $U$，然后才对每个 $\gamma\in[0,\Gamma]$ 选流 $G_\gamma$。每条流都满足

$$
 G_\gamma(0)=U,\qquad
 \min \operatorname{Im} U>0,\qquad
 \max \operatorname{Im} G_\gamma(T_*)<-(B L(U)+a).
$$

## 可以同时指定多大的初始长度

[`Penalty.Local.budget`](../../PenalizedMigration/Carrier/ScaleBudget.lean)给出常数 $D,\tau,b>0$，使每个满足 $\Gamma L^2\le D$ 的 $L>0$ 都可以取为初始长度。共用时间为 $\tau L^4$，共用余量为 $bL$，且 $E(U)L=E(X)L(X)$。

[`Penalty.Local.every_length`](../../PenalizedMigration/Carrier/UniformLengths.lean)可先定 $L$，再同时处理 $0\le\gamma\le D/L^2$。也可先定 $\Gamma$，得到一整段可用的正长度。这是充分条件，未断言阈值最优，也未推出固定正系数时可以任意指定长度。

## 减弱比较条件

[从一个弧长积分控制整条曲线](../WeakTerminal/README.zh.md)给出另一条推导，只需终止弧长测度的弱收敛。

## 复核

在 [PenalizedMigration](../../) 运行 `lake build PenalizedMigration.Carrier.UniformPenaltyScalingAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 667 个模块，已有依赖按源码和编译对象的哈希核对后复用。[公理检查](../../PenalizedMigration/Carrier/UniformPenaltyScalingAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Gap.Penalty` 中 53 个声明，其中 43 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
