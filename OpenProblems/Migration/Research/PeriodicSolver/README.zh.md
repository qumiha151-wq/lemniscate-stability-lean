# 低频高度的独立周期方程

[`periodic_solution`、`Resolves.unique`、`Resolves.neumann` 和 `Resolves.estimate`](../../Migration/Carrier/LowHeight/PeriodicSolver.lean) 处理第 3 节约化密度求解之后的高度方程。给定任意实频率 $\eta$，写 $\omega=1/2+i\eta$，$\mu=\sqrt{1+|\eta|}$。对连续、$2\pi$ 周期的 $f$，求
$$
 y''+(1+\omega)y=f.
$$

## 两个一阶方程

取 $a^2=-(1+\omega)$。先解 $g'=ag+f$，再解 $y'=-ay+g$。第一步使用积分因子，令 $P=2\pi$，$I(x)=\int_0^x e^{-at}f(t)\,dt$，则

$$
 g(x)=e^{ax}\left(\frac{I(P)}{e^{-aP}-1}+I(x)\right).
$$

利用原来的[周期因子估计](../../Migration/Density/Lap.lean)排除分母为零，另一根由指数乘积为一处理。两步都得到周期解。

## 唯一性、端点和峰值

对两个解的差使用零右端估计，得到唯一性。因此 $f(\pi-q)=f(q)$ 时，$y$ 对同一反射为偶，$z=y'$ 为奇，$z(\pm\pi/2)=0$。解对 $f$ 复线性，与平方根的选择无关。

若 $0<\delta\le1/2$，并且 $|f(q)|\le K(\mu+1/(|\sin q|+\delta))$，则[单峰界](../../Migration/Density/Peaks.lean)给出
$$
 \mu |y(q)|+|z(q)|\le560(1+\log(3/\delta))K.
$$

这个标量求解器可以用于合成后的时间频谱，包括频移进入的全部频率。

## 接续证明

[低频时间导数的单权重估计](../SlowSpectrum/README.zh.md)用一个额外频率权重替代逐段尾部估计，同时证明周期高度解的联合连续性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LowHeight.PeriodicSolverAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 176 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LowHeight/PeriodicSolverAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LowHeight` 中 44 个声明，其中 29 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
