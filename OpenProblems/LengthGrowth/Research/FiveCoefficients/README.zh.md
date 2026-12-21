# 曲率方程的五个系数

[`Wing.equation`](../../LengthGrowth/TwoEnds/CurvatureIdentity.lean) 将式 (7) 第一行的非线性受迫项写成

$$
\mathcal N(v,b)=\sum_{i=0}^4 c_i\,\partial_x^iv + K'Q,
$$

其中 $Q$ 是[原函数的二次部分](../PrimitiveSplit/README.zh.md)。这是代数恒等式，适用于各阶导数实际存在的点。

## 为什么高阶项可以单独处理

写 $z=J^{-1}$，$b_1=J'$，$b_2=J''$，$b_3=J'''$。对 $D=z\partial_x$，[链式法则](../../LengthGrowth/TwoEnds/SpatialDerivatives.lean)给出

$$
\begin{aligned}
D^2v &= z^2 v''-b_1z^3v',\\
D^4v &= z^4v^{(4)}-6b_1z^5v^{(3)}
 +(15b_1^2z^6-4b_2z^5)v''\\
 &\quad +(10b_1b_2z^6-15b_1^3z^7-b_3z^5)v'.
\end{aligned}
$$

[基准剖面](../../LengthGrowth/TwoEnds/ChartDerivative.lean)的各阶导数在伸缩区内都为零。把上式代入曲率方程，最高两阶的系数就是 $1-z^4$ 与 $6b_1z^5$。其余系数也只用到扰动 $v$、斜率 $v'$、长度位移以及由它们得到的积分。五个完整公式与[代数验证](../../LengthGrowth/TwoEnds/OperatorFactors.lean)放在同一文件中。

## 统一差值界

沿用[移动区间的记号](../CoordinateBounds/README.zh.md)，$m=\sqrt R\,r$，$d=\|x-y\|/r$。[二至四阶系数](../../LengthGrowth/TwoEnds/HighCoefficients.lean)与[零至一阶系数](../../LengthGrowth/TwoEnds/LowCoefficients.lean)都满足

$$
 \sup_{t,s}|c_i(x)|\le B_i R m,\qquad
 \sup_{t,s}|c_i(x)-c_i(y)|\le B_i R m d .
$$

因而可以在原来的加权 $L^2$ 空间控制每一项，无须对高阶导数作点值估计。$K'Q$ 单独使用[两个衰减因子](../PrimitiveBoundsTime/README.zh.md)。

## 接续证明

[加权空间中的五个乘积](../WeightedProducts/README.zh.md)证明乘积和具有趋零的 Lipschitz 常数。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.FiveCoefficientsAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1043 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/FiveCoefficientsAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 2847 个声明，其中 1992 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
