# 具体修正方程如何给出收缩历史

[`background_pin`、`correction_pin` 和 `shrinking_of_bounds`](../../Migration/Carrier/MaterialPhase/CorrectedHistory.lean) 把[单点有界判据](../ShrinkingHistory/README.zh.md)用于文稿中的四项背景。

在 $q=0$，快脉冲有统一时间上界，两个偶热解的绝对值分别由其可和的傅里叶级数上界控制，奇热解为零。对于修正项 $e^{t/2}Y$，只要 $Y(t,0)$ 在充分早的时间有界就够了。

## 修正解需要满足什么

`RegularCorrection` 保留[修正方程](../ExactChart/README.zh.md)、转弯商的连续性、修正应变的周期性、总高度和总应变在 $t<0$ 的联合光滑性，以及以上单点界。由[通量恢复](../AutomaticFlux/README.zh.md)自动得到通量所需的性质。

当 $\kappa>0$ 且 $N$ 充分大时，[加权界](../ChartPositivity/README.zh.md)给出正性及嵌入性。对满足这些条件的每个修正解、每个参考时刻 $\tau<0$，`shrinking_of_bounds` 给出 `NormalFlow.Shrinking`。这里仍须构造修正解并验证它的内部正则性。

## 接续证明

[把切换时刻移到内部并保留两阶误差界](../InteriorSwitch/README.zh.md)在邻近内部切片合并两档误差，同时得到收缩历史和完整的终端剖面估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MaterialPhase.CorrectedHistoryAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1023 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MaterialPhase/CorrectedHistoryAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MaterialPhase` 中 282 个声明，其中 226 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
