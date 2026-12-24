# 运动曲线上相对高度的时间估计

定义 `E(t)=½∫w(r²+rₛ²)ds`，积分区间长为当前曲长。这里 `r` 是相对高度，`w` 是随曲线移动的空间权重。

## 切向速度为什么消失

[`Moving`](../../Migration/Carrier/RelativeGraph/TransportedHeight.lean)要求普通自由流满足三个运动学公式，分别给出权重、相对高度和相对高度弧长导数在固定弧长比例下的时间导数。

[`Moving.law` 和 `Moving.derivative`](../../Migration/Carrier/RelativeGraph/TransportedHeight.lean)把弧长元的变化一并计入。所有切向速度项之和是 `(v w(r²+rₛ²)/2)ₛ`。两端周期值相同，其积分为零。剩余项只含法向变化和相对高度方程。

## 允许系数随时间出现峰值

[`Moving.balance`](../../Migration/Carrier/RelativeGraph/TransportedHeight.lean)结合[整圈估计](../ClosedHeight/README.zh.md)给出 `E′≤2 cost(m,L) E+∫remainder`。若曲长小于一，只须证明权重及其法向导数处处为零。

[`Moving.propagation`](../../Migration/Carrier/RelativeGraph/TransportedHeight.lean)证明，若 `E′≤v(t)(E+y)`，其中 `y≥0`、`v≥0` 且 `2∫v≤1`，则 `E(S)≤2E(0)+y`。它只用到连续函数在闭区间上的最大值。

[`Moving.center`](../../Migration/Carrier/RelativeGraph/TransportedHeight.lean)在末时刻用空间导数恢复中心高度，允许时间导数仅在开区间上存在。把这一结论用于具体自由流，还需构造权重和参照图像，并估计系数与边界余量。

## 接续证明

[固定观察点的精确参照图像](../FrozenGraph/README.zh.md)对每个观察点固定一个相位和比例，验证所得图像满足原方程，并求出沿移动横坐标的高度与斜率导数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.RelativeGraph.TransportedHeightAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 47 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/RelativeGraph/TransportedHeightAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.RelativeGraph` 中 267 个声明，其中 175 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
