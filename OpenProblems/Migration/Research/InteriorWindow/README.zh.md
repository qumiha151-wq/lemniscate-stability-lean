# 在同一条轨道上提前切换

[`interior_window`](../../Migration/Carrier/ChartRegularity/InteriorWindow.lean) 对任意给定的脉冲族和 `0<κ≤1/10000` 成立。每个充分大的偶数频率都有一条解，以及某个 `τ<0`，使得对所有 `τ<t<0`，同一条解的高度都满足式 (4.1) 和 (4.2)。时间区间和频率有关。余项可以随时刻变化。

- `all_closed` 证明完整图解的七个物理场都连续到终点。正弦为零时，快脉冲的商由角度截断表示，修正量的商由[时间正则性](../TemporalJets/README.zh.md)给出。
- `terminal_limit` 验证高度和前两阶空间导数在整个角度轴上一致收敛。`near_error` 由此把误差估计中的常数从 8 增大到 9，阶数不变。
- `near_switch` 再应用[终点估计](../TerminalTarget/README.zh.md)，保留实际修正路径及任意可用的有限阶时间导数。
- `interior_window` 同时保留过去半轴上的正则嵌入、通量周期性以及一个高度有界的点。该结论不要求预先给出无穷光滑相位。

## 接续证明

[实际物理场的两阶时间导数](../InitialRegularity/README.zh.md)把背景和修正合并，在切换区间所在的图解上给出两阶时间正则性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ChartRegularity.InteriorWindowAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1122 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ChartRegularity/InteriorWindowAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ChartRegularity` 中 103 个声明，其中 81 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
