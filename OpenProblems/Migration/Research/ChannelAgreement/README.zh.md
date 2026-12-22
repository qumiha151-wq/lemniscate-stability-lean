# 两种时间范数下的同一逆算子

[`Rate.Bounds.active` 与 `Rate.Bounds.velocity`](../../Migration/Carrier/Evolution/ChannelEstimates.lean) 控制一个谱值 $\nu$ 下的全部慢频率。令 $p$ 对应于 $L^1([a,b])$ 或 $C([a,b])$，并记

$$
\|x\|_{k,p}=\sum_n (1+|n|)^k \|x_n\|_p .
$$

令 $y$ 是[上一步的解](../SlowSuperposition/README.zh.md)，$c\ge 2d>0$。给定 $k$，令 $H$ 是[共同上界](../../Migration/Carrier/Evolution/ChannelBounds.lean)的第 $k$ 阶矩。它与物理时间区间的长短、慢时钟的速度、谱值及时间范数的选择无关。

* 对所有 $\nu$，有 $\|\partial_\tau y\|_{k,p}\le (1+H/d)\|x\|_{k,p}$。
* 若 $|\nu|\ge\delta>0$，有 $(1+|\nu|^{1/4})^4\|y\|_{k,p}\le (1+8(1+\delta)/(d\delta))H\|x\|_{k,p}$。在输入为零的通道上同样成立，这允许后续删去平移方向。
* [连续路径估计](../../Migration/Carrier/Evolution/ChannelDerivative.lean)给出 $\|y\|_{k,\infty}\le H\|x\|_{k,1}$。

## 为什么可以共用证明

[`Scale`](../../Migration/Carrier/Evolution/TimeScale.lean) 用连续路径到所选空间、再到积分等价类的两个线性映射表达同一条路径。[方程](../../Migration/Carrier/Evolution/Channel.lean)以任意两时刻的积分恒等式刻画时间导数。四阶增益只用在解本身。估计导数时直接控制 $\nu c y$，无需除以 $\nu$。

Lean 还证明了[线性性](../../Migration/Carrier/Evolution/ChannelLinear.lean)和[相容性](../../Migration/Carrier/Evolution/ChannelAgreement.lean)。连续输入放入 $L^1$ 后，解仍是同一条连续路径，时间导数对应同一等价类。

## 接续证明

[全部谱值的加权估计](../SpectralSuperposition/README.zh.md)把单个谱值的估计推广到任意谱值族。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Evolution.ChannelAgreementAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 149 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Evolution/ChannelAgreementAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Evolution` 中 409 个声明，其中 297 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
