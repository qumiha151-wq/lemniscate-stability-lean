# 局部截断与法向力的积分代价

用已有距离权重 `u`，记 `Q=max(u−1/2,0)`。旧的三个空间积分分别为加权弯曲能量 `P=½∫u³k²`、加权耗散 `Z=∫u³F²` 和局部长度 `J=∫Q²`。

## 比原窗口更窄的截断

令 `χ=max(4u−3,0)`，取能量权重 `χ⁴⁰⁰`，边缘余量取 `δ⁸⁸χ`。这使得权重及所需导数在 `u≤3/4` 时都为零。高次幂只是为了在求两次导数后仍保留足够的小量。

[`transported`](../../Migration/Carrier/RelativeGraph/LocalHeightWeight.lean)证明截断随曲线运动的导数公式，包括跨越支集边界的一刻。[`Tiny.margin` 和 `Tiny.on_window`](../../Migration/Carrier/RelativeGraph/LocalHeightWeight.lean)取距离权重的尺度为 `δ⁴`，用 `2560000δ≤1` 给出[闭曲线比较](../ImmersedComparison/README.zh.md)所需的截断导数界。

[`long_enough`](../../Migration/Carrier/RelativeGraph/LocalHeightWeight.lean)证明若 `P<1/64` 且截断非零，则曲长至少为一。它只用闭合曲线的能量与长度乘积下界和加权分段积分。

## 只用已有三种积分

取 `v=16u²|F|Q(|k|+b)`，其中 `b≥0`。[`rate_on` 和 `rate_integral`](../../Migration/Carrier/RelativeGraph/LocalHeightWeight.lean)证明在截断支集上 `v≥|F|(|k|+b)`，并且

`(∫v)² ≤ 256Z(4P+2b²J)`。

所以无需控制法向力的逐点最大值。剩下的工作是把这些界沿时间积分，并估计截断误差和初值。

## 接续证明

[初值、边缘和末时刻的误差](../LocalExpense/README.zh.md)把边缘项写成加权空间积分的显式组合，并证明演化期间只要相对高度的粗界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.RelativeGraph.LocalHeightWeightAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 50 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/RelativeGraph/LocalHeightWeightAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.RelativeGraph` 中 459 个声明，其中 303 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
