# 从准周期微分方程到傅里叶矩阵

[`Chain.eigen_row`](../../Migration/Carrier/Frequency/CellMatrix.lean) 从逐点方程推出每一行的绝对收敛级数恒等式。令 $U,V$ 是光滑 $2\pi$ 周期函数，$\xi,\mu$ 为实数。设

$$
f^{(4)}+(Vf')'+Uf=\mu f,\qquad
f(x+2\pi)=e^{2\pi i\xi} f(x).
$$

只要求 $f$ 有连续的四阶导数。记 $z_n$ 为相对于 $e^{i(n+\xi)x}$ 的归一化系数，$U_l,V_l$ 为普通傅里叶系数。Lean 证明

$$
\sum_l \left(U_l-(n+\xi)(n-l+\xi)V_l\right)z_{n-l}
=(\mu-|n+\xi|^4)z_n .
$$

* [准周期分部积分](../../Migration/Carrier/Frequency/TwistedDerivative.lean)中测试函数的共轭因子抵消边界相位。相同的准周期律自动传给各阶导数，无须除以 $n+\xi$。
* [周期系数的衰减](../../Migration/Carrier/Frequency/RapidModes.lean)用一阶公式递推。[展开](../../Migration/Carrier/Frequency/Synthesis.lean)接入 Mathlib 的圆周傅里叶定理，再经[逐项积分](../../Migration/Carrier/Frequency/SeriesMean.lean)得到[乘积公式](../../Migration/Carrier/Frequency/Multiplier.lean)。
* [矩阵元估计](../../Migration/Carrier/Frequency/FourierEntry.lean)取 $K_l=|U_l|+(1+|l|)|V_l|$。于是 [`CellEigen.envelope`](../../Migration/Carrier/Frequency/CellMatrix.lean) 对平方和为一的系数给出[双向估计](../TwoWay/README.zh.md)所需的逐向量条件。$K$ 与相位、特征值均无关。

[`MatrixEq.envelope`](../../Migration/Carrier/Frequency/MatrixBound.lean) 只在 $z_n\ne 0$ 的行使用方程，因而也适用于补零的有限截断。这里尚未构造完备特征基。

## 接续证明

[雅可比算子的双向估计与谱隙](../JacobiSystem/README.zh.md)将这个结论用于实际载波和归一化的特征函数族。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Frequency.CellMatrixAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 24 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Frequency/CellMatrixAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Frequency` 中 248 个声明，其中 173 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
