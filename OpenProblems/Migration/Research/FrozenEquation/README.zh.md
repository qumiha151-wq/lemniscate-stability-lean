# 式 (10.8) 的两个右端和四阶算子

[`Frozen.separated` 和 `Frozen.periodic`](../../Migration/Carrier/Evolution/FrozenEquation.lean) 给出快、慢两个傅里叶指标中的演化方程。输入在指定的加权绝对和空间，时间范数可以是积分范数或连续路径的一致范数。

* 对 $|\xi|\le1$ 且 $e^{2\pi i\xi}\ne1$，解满足 $y_\tau+c\mathcal J_\xi y=f$。
* 对 $\xi=0$，解满足 $y_\tau+c\mathcal J_0 y=Q_0 f$。这里的投影和[去掉两个平移矩](../PeriodicProjection/README.zh.md)的操作一致。

两个等式都用[积分恒等式和收敛级数](../../Migration/Carrier/Evolution/JacobiEvolution.lean)表述。

## 怎样识别微分算子

记 $U=3p^2-k^4/2$，$V=5k^2/2$。对于每个固定慢频率，[`Frozen.jacobi_formula`](../../Migration/Carrier/Evolution/JacobiOperator.lean) 给出的精确公式为

$$
(\mathcal J_\xi y)_l=(l+\xi)^4 y_l+
\sum_m \big[\widehat U_m-(l+\xi)(l-m+\xi)\widehat V_m\big] y_{l-m}.
$$

这就是 $\partial_\xi^4+\partial_\xi V\partial_\xi+U$ 的傅里叶矩阵，其中 $\partial_\xi=\partial_y+i\xi$。

[单个特征函数的矩阵恒等式](../../Migration/Carrier/Evolution/JacobiRows.lean)由微分方程直接推出，即使第 $l$ 个系数为零也成立。因为固定输出行的矩阵系数绝对可和，归一化特征函数的各个傅里叶系数模至多为一，[两重求和可以交换](../../Migration/Carrier/Evolution/JacobiDouble.lean)。由此[将算子穿过谱展开](../../Migration/Carrier/Evolution/JacobiExpansion.lean)，再接到[时间方程](../RestoreEquation/README.zh.md)。

[谱隙与输入投影](../../Migration/Carrier/Evolution/FrozenGap.lean)也在同一证明中处理。给定 $\rho>0$，所有 $|e^{2\pi i\xi}-1|\ge\rho$ 的通道与 $\xi=0$ 的非零通道可以使用同一个正谱隙。

## 接续证明

[式 (10.8) 的共同线性右逆](../FrozenInverse/README.zh.md)合并谱方程、端点条件和两种时间范数下的一致估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Evolution.FrozenEquationAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 190 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Evolution/FrozenEquationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Evolution` 中 562 个声明，其中 402 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
