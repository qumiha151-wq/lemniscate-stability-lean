# 长周期上的精确背景解

[`exact_background`](../../Migration/Carrier/Orbit/ExactBackground.lean) 将给定正则相位变成满足原几何法向方程的周期曲线。这是 `12 慢背景求解的有限正则性结论。

设 $A<B$，相位 $Y$ 在稍大闭区间上光滑、正则，在空间上 $2\pi$ 周期，并在 $[A,B]$ 上满足相位方程。固定非负整数权阶 $j$。对所有充分大的正整数 $n$，在慢时间 $\kappa\tau/n^2\in(A,B)$ 上，得到

$$
X=X_b+H_f,\qquad |f|_{j,\infty}\le M/n^2.
$$

其中 $X_b$ 是原移动近似解，$H_f$ 由[几何右逆](../GeometricInverse/README.zh.md)给出。$M$ 与 $n$ 无关。这里 $f$ 是右逆的输入，不能把这个量级直接当作位移的位置界。

## 已核实的几何结论

`OrbitLaw` 逐项要求周期 $2\pi n$、每个时间切片空间 $C^4$、逐点时间可微、切向量处处非零，并且

$$
\langle X_\tau,N_X\rangle + F_X=0 .
$$

速度的切向分量未作限制。`physical_solution` 把多项式方程的解变成上述法向演化。`track_period` 和 `shift_period` 分别证明背景与位移闭合。

## 一次联合收缩

1. [`uniform_bounds`](../../Migration/Carrier/Orbit/UniformFields.lean) 对五个固定系数、五个基准几何量和右逆给出的变化建立统一的界。
2. [`nonlinear_estimate`](../../Migration/Carrier/Orbit/NonlinearEstimate.lean) 把这些界代入[多项式余项估计](../PolynomialEstimate/README.zh.md)，得到与周期数无关的收缩条件。
3. [`simultaneous`](../../Migration/Carrier/Orbit/CoupledEquation.lean) 选取同一个小半径，同时保证收缩和速度非零。`solve_background` 取附加层为零，用 $O(n^{-2})$ 的初始误差得到精确背景解。

`simultaneous` 也允许给定附加层，条件是其大小和剩余误差满足规定的界。构造实际离开驻波的附加层、选取产生大迁移的相位以及连接后续演化仍是独立问题。单凭本页定理不能推出任意迁移距离。

## 接续证明

[精确解的位置、平移与切向误差](../PhysicalProfile/README.zh.md)给出整个慢时间区间上的位置估计和内部时间的切向误差。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Orbit.ExactBackgroundAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 607 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Orbit/ExactBackgroundAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Orbit` 中 242 个声明，其中 172 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
