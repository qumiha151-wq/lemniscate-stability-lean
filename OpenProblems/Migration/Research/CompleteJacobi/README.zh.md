# 光滑雅可比特征基的存在和一致估计

[`complete_jacobi`](../../Migration/Carrier/Frequency/CompleteJacobi.lean) 证明对每个 $|\xi|\le 1$，载波雅可比算子有一组完备正交归一的光滑准周期特征函数。它们满足原实值 `Jet` 方程的复化形式、[双向加权估计](../TwoWay/README.zh.md)以及[非零周期支和分离相位支的谱隙](../JacobiSystem/README.zh.md)。常数与相位及所选特征基无关，谱隙常数允许依赖预先指定的分离量。

完备性在乘以 $e^{-i\xi x}$ 后的圆周 $L^2$ 空间中表述。[`cell_basis`](../../Migration/Carrier/Frequency/CellBasis.lean) 也适用于任意实值光滑周期系数 $U,V$ 的四阶算子 $f^{(4)}+(Vf')'+Uf$。谱隙部分则使用了特定载波的结构。

## 从紧算子回到经典解

1. 对[移位逆算子](../SelfAdjointShift/README.zh.md) $S$，用 Mathlib 的紧自伴谱定理和[各特征空间的正交基](../../Migration/Carrier/Frequency/CompactBasis.lean)拼成整个空间的希尔伯特基。单射性保证特征值 $r\ne0$。
2. 设 $Sx=rx$。在 $S((L+|n+\xi|^4)e_n+Be_n)=e_n$ 中与 $x$ 取内积，利用自伴性，得到[原矩阵每一行的方程](../../Migration/Carrier/Frequency/WeakMatrix.lean)，对应 $\mu=r^{-1}-L$。
3. [`matrix_basis`](../../Migration/Carrier/Frequency/MatrixBasis.lean) 从归一化与矩阵方程推出系数的所有多项式矩绝对可和。此处尚未使用特征函数的可微性。
4. [逐项求导](../../Migration/Carrier/Frequency/SmoothSeries.lean)恢复光滑准周期函数。[系数提取与唯一性](../../Migration/Carrier/Frequency/SeriesCoefficients.lean)保证它代表原向量。[`row_to_eigen`](../../Migration/Carrier/Frequency/DifferentialRecovery.lean) 把每一行的等式还原成逐点微分方程。

由此，第 10.3 节换基估计所用的光滑完备特征基已有构造。时间方程 (10.8) 的解和估计仍是独立的证明任务。

## 接续证明

[换基互逆与周期投影](../PeriodicProjection/README.zh.md)证明两种变换互逆，并把谱投影识别为原来的几何操作。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Frequency.CompleteJacobiAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 95 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Frequency/CompleteJacobiAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Frequency` 中 537 个声明，其中 382 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
