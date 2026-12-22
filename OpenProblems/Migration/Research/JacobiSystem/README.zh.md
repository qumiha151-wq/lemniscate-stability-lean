# 雅可比算子的双向系数估计和谱隙

[`jacobi_system_estimates`](../../Migration/Carrier/Frequency/JacobiSystem.lean) 适用于载波雅可比算子的任意正交归一特征函数族、$|\xi|\le 1$、任意非负整数阶和复 Banach 空间值系数。常数与所选函数族、相位及其指标集无关。定义 $p=k'$，则

$$
\mathcal J f=f^{(4)}+(Vf')'+Uf,\qquad
V=\tfrac52 k^2,\quad U=3p^2-\tfrac12 k^4 .
$$

## 怎样接到原算子

* [`jacobi_iff`](../../Migration/Carrier/Frequency/JacobiEquivalence.lean) 证明[准周期方程](../CellMatrix/README.zh.md)与两个实值 `Jet` 组成的原方程等价，使用的是[实际曲率系数](../../Migration/Carrier/Frequency/JacobiCoefficients.lean)。
* [去掉相位](../../Migration/Carrier/Frequency/Untwist.lean)后把函数放入圆周 $L^2$，使用总质量为一的测度。[`toCell_cf`](../../Migration/Carrier/Frequency/CellHilbert.lean) 证明希尔伯特坐标正好等于原系数。[归一化和贝塞尔不等式](../../Migration/Carrier/Frequency/OrthoMatrix.lean)由正交性推出。
* [`CellOrtho.estimates`](../../Migration/Carrier/Frequency/CellOrtho.lean) 接入[双向换基估计](../TwoWay/README.zh.md)。[两种变换](../../Migration/Carrier/Frequency/TwoTransforms.lean)分别使用 $z_{in}$ 和 $\overline{z_{in}}$，并证明加权绝对和的有界性以及各坐标级数的收敛。

## 哪些模有统一谱隙

固定 $\rho>0$。在 $|e^{2\pi i\xi}-1|\ge\rho$ 的支上，或在 $\xi=0$ 且 $\mu\ne0$ 的周期支上，存在统一的 $\delta>0$ 使 $|\mu|\ge\delta$。周期支的非零特征函数[自动消去两个平移矩](../../Migration/Carrier/Frequency/PeriodicConstraint.lean)，由此可以直接调用[原谱隙证明](../../Migration/Carrier/SpectralGap.lean)。详见 [`jacobi_gap`](../../Migration/Carrier/Frequency/CellGap.lean)。

本组对任意正交归一族成立。要对所有右端求解 (10.8)，还须证明完备性、处理周期零模并验证时间估计。

## 接续证明

[傅里叶矩阵的紧自伴逆算子](../SelfAdjointShift/README.zh.md)从矩阵列直接构造移位后的逆算子。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Frequency.JacobiSystemAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 73 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Frequency/JacobiSystemAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Frequency` 中 349 个声明，其中 249 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
