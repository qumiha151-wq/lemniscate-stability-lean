# 任意阶时间导数下的二阶余项

[`Time.Regular.time_error`](../../Migration/Carrier/WaveFlow/TemporalTaylor.lean) 设 $F$ 在[前述函数类](../TemporalClosure/README.zh.md)中有 $j$ 阶时间正则性。以 $h$ 表示波数倒数，记
$$
 R = F(0)+h\partial_h F(0)-F(h).
$$
则存在一个常数 $C_j$，使得
$$
 |\partial_r^j R|
 \le C_j|\lambda|h^2 e^{r/2}
$$
对全部 $r\le0$ 成立。负时间上取普通导数，在 $r=0$ 取左导数。Lean 里统一使用 `iteratedDerivWithin` 和区间 $(-\infty,0]$。

## 证明

1. `Basic.error_bound` 沿 $h$ 方向应用两次中值估计。二阶导数保留线性振幅和时间衰减因子。
2. `Regular.represent` 为 $F$ 和 $R$ 的时间导数选择同一个函数及其余项，具体用到了时间求导与一次泰勒多项式的交换。
3. 对选出的函数应用第一步。`Regular.time_smooth` 还独立给出闭半轴上的可微阶数，保证所估计的导数确实存在。

以上是一般引理。应用到内部波列还要从两个时间方程推出相应的正则性。

## 接续证明

[两个非线性时间方程的同时递推](../TimeBootstrap/README.zh.md)证明内部波形及其归一化残差的任意阶时间估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.TemporalTaylorAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 58 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/TemporalTaylorAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 1404 个声明，其中 1032 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
