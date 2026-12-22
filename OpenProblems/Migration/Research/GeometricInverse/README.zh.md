# 原法向方程的方向导数右逆

[`Solver.right_inverse`](../../Migration/Carrier/Reconstruction/GeometricInverse.lean) 给出原归一化法向误差的方向导数。记 $X_b$ 为移动近似解，$\mathcal E$ 为法向速度与弹性力之和除以慢变量速度。对加权绝对可和的连续时间系数 $f_q$，取右逆构造的方向 $H_f$，则在时间区间内部逐点有

$$
\left.\frac{d}{ds}\right|_{s=0}\mathcal E(X_b+sH_f)
=\operatorname{Re}\sum_{q\in\mathbb Z} f_q(\tau)e^{iqx/n}.
$$

`Background.solvers` 断言对满足条件的给定光滑相位和固定权阶，所有充分大的正整数 $n$ 都有这样的右逆，估计常数可统一选取。`Solver.cancel` 取近似解自身的误差作为输入，并反向扰动，得到导数 $-\mathcal E(X_b)$。

## 有限阶导数为什么足够

- [`Fourth.equilibrium`](../../Migration/Carrier/Reconstruction/FourthVariation.lean) 以四阶空间正则性验证五个复变量写成的标量方程。在速度非零处，它的零点正是原法向方程的解。`Fourth.normalized_d` 进一步给出归一化误差的方向导数。
- [`Fourth.lift_fields`](../../Migration/Carrier/Reconstruction/HorizontalJets.lean) 证明水平修正只用到六阶空间导数，以及 $U,U_x,U_{xx}$ 的时间导数。
- [`Response.regularity`](../../Migration/Carrier/Reconstruction/AdmissibleTests.lean) 将这些要求逐项落实到[重建的周期位移](../InteriorResponse/README.zh.md)。法向项只需四阶空间导数和一次时间导数。

该结论给出一阶抵消。要在有限位移下解出误差为零的曲线，还需控制非线性余项。

## 接续证明

[合并处理慢背景和局部扰动](../CoupledProduct/README.zh.md)建立慢背景、总场与二者之差的统一乘积界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Reconstruction.GeometricInverseAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 588 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Reconstruction/GeometricInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Reconstruction` 中 271 个声明，其中 198 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
