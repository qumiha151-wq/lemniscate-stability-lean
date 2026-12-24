# 直接比较闭浸入曲线和参照图像

令普通自由流的弧长参数为 `s`，位置为 `(X,Y)`，取一张满足图像方程的参照图像 `V`。用

`r(t,s)=Y(t,s)−V(t,X(t,s))`

衡量相对高度。即使很多点有相同的横坐标，每个点的高度差也有定义。整个论证不除以 `Xₛ`。

## 从运动方程推出能量恒等式

[`Compare.arc`、`Compare.speed_s` 和 `Compare.flux_s`](../../Migration/Carrier/RelativeGraph/ImmersedComparison.lean)给出相对高度沿弧长的各阶导数和两个通量公式。用切线转速表示法向力的弧长导数，可以直接利用自由流已有的联合连续性。

[`Compare.height_t`、`Compare.slope_t` 和 `Compare.moving`](../../Migration/Carrier/RelativeGraph/ImmersedComparison.lean)结合[参照图像的链式法则](../FrozenGraph/README.zh.md)，从曲线运动方程推导[时间能量估计](../TransportedHeight/README.zh.md)的全部运动学条件。两项周期性都由曲线闭合和权重周期性推出。

## 需要估计哪些量

[`Compare.growth`](../../Migration/Carrier/RelativeGraph/ImmersedComparison.lean)只在截断起作用处要求实际曲率上界、权重导数界和法向速度的积分代价。参照图像前四阶空间导数满足 `|∂ʲV|≤b²≤1`。实际曲线的切向方向不限。若曲长小于一，需证明截断在整圈上失效。

[`Compare.observe`](../../Migration/Carrier/RelativeGraph/ImmersedComparison.lean)控制权重为一处的高度误差。要用于特定初值，还须选定截断和图像，并控制时间积分、初始能量和截断边缘的误差。

## 接续证明

[局部截断和法向力的代价](../LocalHeightWeight/README.zh.md)构造支集更窄的截断，证明曲长过短时截断失效，并把速度代价归结为三个已有的空间积分。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.RelativeGraph.ImmersedComparisonAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 49 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/RelativeGraph/ImmersedComparisonAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.RelativeGraph` 中 411 个声明，其中 264 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
