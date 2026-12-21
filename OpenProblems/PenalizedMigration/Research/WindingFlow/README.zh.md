# 用一个常数模处理非零转数

简单闭曲线绕一圈后，切线向量回到原值，连续选取的切线角却可以增加或减少 $2\pi$。此前[惩罚流的频谱系统](../../PenalizedMigration/ChargeSystem.lean)从周期切线角出发。这里将提升后的角写成

$$
 \theta(x)=mx+f(x),\qquad f(x+2\pi)=f(x).
$$

若 $m$ 为整数，这正好允许转数为 $m$ 的切向量。单独的频谱论证对任意实数 $m$ 都成立，曲线的首尾闭合另行处理。

## 只在一阶导数中加入常数模

设 $K=m+f_x$，$W=f_{xx}$，$\sigma=W^2-K^4/2$，$\mu=\gamma\rho^2$。记 $\langle\cdot\rangle$ 为周期平均，$\mathcal D$ 为先去平均再取零均值原函数的算子。[新系统](../../PenalizedMigration/Carrier/WindingSystem.lean)把下式中的非线性项写成频谱运算

$$
 f_t+f_{xxxx}
 = -\tfrac52 K^2 W + K\mathcal D\sigma
   + \mu\bigl(W+K\mathcal D(K^2)\bigr),
 \qquad
 \mu_t=-2\mu\langle\sigma+\mu K^2\rangle .
$$

这里使用等速规范下的归一化时间。上式中的 $m$ 仅通过 $K$ 进入。[常数模](../../PenalizedMigration/Carrier/WindingMode.lean)在所有时刻精确等于 $m$，一阶导数的所有非零傅里叶模均与 $f_x$ 相同，非线性乘积则保留 $m$ 的贡献。Lean 证明 $m=0$ 时整个新算子等于旧算子。

## 固定有限时间段上的扰动

对每个固定的 $m$，[`Winding.Feasible.near`](../../PenalizedMigration/Carrier/WindingInverse.lean)证明，若给定时间带上已经有一个频谱解，则全部充分近的频谱初值也有唯一解，而且解对初值光滑。这一步使用原项目关于时间局部算子的逆函数定理。新证明验证了算子的光滑性、实值对称性、平移对称性以及在某时刻只使用该时刻输入的性质。

[`Winding.perturb`](../../PenalizedMigration/Carrier/WindingPerturbation.lean)专门用于从 $\mu(0)=0$ 出发的光滑实初值。它保持初始周期余项不变，只改变标量初值。参数在零附近恰为所需的初始系数。解保持实值，对参数和空间平移光滑。[初始迹与标量时间导数](../../PenalizedMigration/Carrier/WindingTrace.lean)已从积分方程求得。

这一组先解决频谱上的局部扰动。还需识别物理空间中的各项，提供自由曲线流对应的频谱解，并验证曲线重建、闭合和物理时钟。

## 接续证明

[提升角度的微分方程](../WindingRates/README.zh.md)把频谱积分方程还原为逐点方程，并验证物理系数保持不变。

## 复核

在 [PenalizedMigration](../../) 运行 `lake build PenalizedMigration.Carrier.WindingFlowAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 513 个模块，已有依赖按源码和编译对象的哈希核对后复用。[公理检查](../../PenalizedMigration/Carrier/WindingFlowAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Winding` 中 60 个声明，其中 47 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
