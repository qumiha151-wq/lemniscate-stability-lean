# 四项背景至二阶的末端连续性

[`Trace.full` 和 `Rates.end_budget`](../../Migration/Carrier/MaterialPhase/ClosedTraces.lean) 把[内部切换](../InteriorSwitch/README.zh.md)中的连续性和终端误差假设还原到修正项本身。

## 联合连续性从哪里来

1. 快脉冲的每个角度切片满足统一的一阶时间导数界。沿时间用中值定理，再沿角度用固定时刻的连续性，得到联合连续性。这对脉冲高度及前两阶角度导数都适用。
2. 两个偶热解的角度导数由可和的级数上界控制，奇热解为有限项光滑和。
3. 加入 $e^{t/2}Y$ 后，只需修正 $Y,Y_q,Y_{qq}$ 在闭半轴联合连续，就得到总高度和两阶空间导数的同一结论。

## 终端修正

`Rates` 在已有的斜率与应变加权界外，只取高度界和末端的二阶导数界。结合修正方程中一阶、二阶导数的定义，可直接推出 $Y(0,\cdot)$ 的两档误差估计以及过去所需的单点界。这些结论不依赖任何末端高阶时间正则性。

## 接续证明

[从角度修正到原参数的普通弹性流](../OrdinaryPassage/README.zh.md)验证空间与时间缩放，并把放大后全曲线严格正高度转成单次切换条件。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MaterialPhase.ClosedTracesAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1025 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MaterialPhase/ClosedTracesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MaterialPhase` 中 333 个声明，其中 257 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
