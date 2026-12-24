# 非零复向量的导数商

把平面向量写成复数。令 `Γ=(cos q,y)`，`W=D Γ_q`，并用[归一化角](../MetricAngle/README.zh.md)表示各个量。这里的时间偏导数固定新角度 `x`。

[`Seed.ratio_conservation`](../../Migration/Carrier/ChartRegularity/StressQuotient.lean) 证明

$$
u=\frac{W_x}{W},\qquad R=\frac{W_t}{W},\qquad \partial_t u=\partial_x R .
$$

正则性和度量正性保证 `W` 处处非零。只取导数和原函数的比值，无需选取复对数分支。

关键是先用向量方程把 `u` 写成原图速度、位置、切向量和度量的代数式。`Seed.velocity_first` 通过积分换序恢复速度的空间导数。由此 `Seed.slope_first` 证明导数商具有连续偏导数，再用 `commute_ratio` 得到守恒式，避免预先假定三阶空间导数存在。

## 接续证明

[两种时间方向的热方程](../ConjugateEquation/README.zh.md)消去共同的实伸缩率，得到具有共轭扩散主项的经典方程。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ChartRegularity.StressQuotientAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1126 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ChartRegularity/StressQuotientAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ChartRegularity` 中 349 个声明，其中 264 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
