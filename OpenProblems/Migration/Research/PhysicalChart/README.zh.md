# 闭半轴上的原方程、嵌入性与切换误差

[`physical_rows`、`slice_errors` 和 `exists_chart`](../../Migration/Carrier/ChartRecovery/PhysicalChart.lean) 把三行实值方程接回 `Correction.Solves`，再利用已验证的几何推导得到 `Realized`。

## 已证明的推论

- 同一条路径在 `t≤0` 满足原稿 (2.1) 的变量关系和微分方程。质量在 `t=0` 使用左侧导数。
- 取 `C=8`、`p=1`，斜率修正与 `RB` 满足 `Correction.Weighted`。由此得到正质量、正密度和每个过去时刻的嵌入性。
- 高度修正在每个时刻有两个连续空间导数。其值和斜率至多为 `8(1+log N) r_*`，二阶导数再乘 `N+1/e`。该界也适用于切换时刻。

## 使用条件

`exists_chart` 假设 `Regime`、`ProfileBounds`、`EndEstimate`。在充分大的尺度还要求 `Matched`，即实际背景延拓在过去半轴取指定的值且符合空间反射条件。这样可单独对偶整数尺度验证匹配。

本组完成的是从这些背景条件到嵌入图的推论。构造相应延拓、证明所需的高阶光滑性及完成后续演化仍需各自验证。

## 接续证明

[快脉冲和共同截断](../PulseExtension/README.zh.md)构造七个快剖面及其带权延拓、正时间乘子和同时适用于两种热解的角度截断。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ChartRecovery.PhysicalChartAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 211 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ChartRecovery/PhysicalChartAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ChartRecovery` 中 208 个声明，其中 170 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
