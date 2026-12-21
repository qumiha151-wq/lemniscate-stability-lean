# 从加权速度到端点位移

设 $p(t)=e^{\eta t/2}a'(t)$，$\eta>0$，$p\in L^2(0,\infty)$。取 $a(0)=0$。位移由

$$
a(t)=\int_0^t e^{-\eta s/2}p(s)\,ds
$$

给出。[`Motion.integrate_norm`](../../LengthGrowth/TwoEnds/PositionSharp.lean) 证明从速度空间到有界连续位移的算子范数恰为 $1/\sqrt\eta$。

## 极限与误差

[`position_absolute`](../../LengthGrowth/TwoEnds/RateIntegral.lean) 给出任一有限时间区间上的绝对连续性。导数几乎处处等于 $e^{-\eta t/2}p(t)$，当速度有连续代表时对每个 $t>0$ 成立。令 $a_\infty$ 表示速度在正半轴上的总积分，分别有

$$
|a(t)|\le \frac{\|p\|_2}{\sqrt\eta},\qquad
|a_\infty-a(t)|\le \frac{e^{-\eta t/2}}{\sqrt\eta}\|p\|_2.
$$

[尾积分](../../LengthGrowth/TwoEnds/TailPairing.lean)等于 $p$ 与 $1_{(t,\infty)}e^{-\eta s/2}$ 的内积，后者的[精确范数](../../LengthGrowth/TwoEnds/DampingNorm.lean)给出第二个不等式。取 $p(s)=e^{-\eta s/2}$ 并让 $t$ 趋于无穷，得到第一个不等式的最优常数。

[双端位移](../../LengthGrowth/TwoEnds/Displacements.lean)采用两个分量的最大范数，保留相同的界。[`length_derivative`](../../LengthGrowth/TwoEnds/LengthDirections.lean) 把[两端速度](../EndpointVelocity/README.zh.md)及任意额外速度输入代回线性长度方程。

## 接续证明

[三个方程的共同右逆](../LinearSystem/README.zh.md)将位移直接接入带初始约束的线性演化。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.EndDisplacementAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 972 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/EndDisplacementAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 2127 个声明，其中 1487 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
