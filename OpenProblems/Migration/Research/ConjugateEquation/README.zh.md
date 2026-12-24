# 一对方向相反的热方程

[`Seed.evolution`、`Seed.speed_equation` 和 `Seed.classical`](../../Migration/Carrier/ChartRegularity/ConjugateEquation.lean) 作用在[归一化角坐标](../MetricAngle/README.zh.md)上。写 `u=W_x/W`，`W=D Γ_q`，`v=β x_q−x_t`，其中 `x_q=c(t)/D`。设 `α` 为图的伸缩率。

$$
u_t=\partial_x\!\left(c^2\overline{u_x}+\alpha+c^2\overline{u^2}+vu\right),
\qquad
\partial_x(v-2c^2\operatorname{Re}u)
=2\alpha-\frac{c'}c+2c^2\operatorname{Re}(u^2).
$$

推导的关键是同一个量出现了两次。对向量方程求导得到 `Seed.stress_reduction`，对 `|W|²=Dm` 使用质量方程得到 `Seed.trace_rate`。消去共同的实系数后，二阶项恰好是 `c²` 乘以 `u_{xx}` 的复共轭。

`Seed.ratio_xx` 从[导数商守恒式](../StressQuotient/README.zh.md)反推出连续的二阶空间导数。因此这里是经典等式。实部的主项为正向热扩散，虚部为反向热扩散。速度 `v` 中除去 `2c² Re u` 的部分是一个空间原函数，其导数不含 `u` 的导数。

## 接续证明

[共轭热方程的一阶增益](../HeatGain/README.zh.md)分别从左右两端估计实部和虚部，再在同一个内区间上恢复一阶空间正则性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ChartRegularity.ConjugateEquationAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1127 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ChartRegularity/ConjugateEquationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ChartRegularity` 中 403 个声明，其中 310 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
