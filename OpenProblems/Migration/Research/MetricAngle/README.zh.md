# 把变系数空间导数改写成常系数空间导数

[`Seed.grid_first`、`Seed.lift_back` 和 `Seed.dt_pull`](../../Migration/Carrier/ChartRegularity/MetricAngle.lean) 给出只需有限阶正则性的角度变换。设

$$
c(t)=\frac{2\pi}{\int_0^{2\pi}D(t,q)^{-1}\,dq},
\qquad x(t,q)=c(t)\int_0^qD(t,r)^{-1}\,dr .
$$

导数 `x_q=c/D` 严格为正。增加一个旧周期恰好增加一个新周期。因此角度变换在实线上双射，同时给出圆周上的坐标。正逆映射均有联合连续的一阶偏导数。

沿新坐标求导就是 `∂x=(D/c)∂q`。这使得 `D∂q=c(t)∂x`。`Seed.dt_pull` 表明固定新角度求时间导数时，须从旧时间导数中减去 `x_t∂x`。`Seed.grid_mixed` 还验证了混合导数公式。以上公式都在转点成立。

## 接续证明

[复切向量的导数商守恒式](../StressQuotient/README.zh.md)直接对非零复向量取导数商，证明恒等式 ∂t(Wx/W)=∂x(Wt/W)。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ChartRegularity.MetricAngleAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1125 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ChartRegularity/MetricAngleAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ChartRegularity` 中 290 个声明，其中 222 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
