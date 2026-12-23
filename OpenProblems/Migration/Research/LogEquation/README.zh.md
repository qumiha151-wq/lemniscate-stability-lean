# 所有阶的对数厚度方程

[`Params.log_equation`](../../Migration/Carrier/MovingDensity/LogEquation.lean) 允许输入也依赖厚度。固定基点 $d$ 和频率 $\omega$，令 $s(t)=A(de^t,\omega)^{-1}f(t)$。由[公共空间上的双射](../DomainEquivalence/README.zh.md)以及可逆算子的开放性，$s$ 在零点附近满足原算子方程。即使基点恰好是厚度上限，也能在它的两侧求导。

## 为什么只需要低阶解

设 $U=dA_1$、$V=d^2 A_2$，则
$$
 A(de^t,\omega)=A(d,\omega)+(e^t-1)U+(e^{2t}-1)V .
$$
写 $s_j=s^{(j)}(0)$，$f_j=f^{(j)}(0)$。Leibniz 公式给出
$$
 A(d,\omega)s_j=f_j-
 \sum_{i=1}^j \binom ji (U+2^i V)s_{j-i}.
$$
两个变化系数在基点都为零。于是每一阶都用同一个逆，右端没有待求的 $s_j$。推导适用于任意可微至所有阶的数据曲线，特别包括与厚度无关的输入。

## 接续证明

[两个变化项保持原有权重](../WeightPreservation/README.zh.md)在原加权范数中分别控制两个变化项，转弯点也包括在内。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingDensity.LogEquationAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 30 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingDensity/LogEquationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingDensity` 中 306 个声明，其中 189 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
