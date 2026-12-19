# 由拐点数与转数估计峰值应力

[计数公式](../../SolitonClassification/Limits/WindingBounds.lean) · [单周期误差](../../SolitonClassification/Limits/UniformRates.lean) · [由转角反推峰值](../../SolitonClassification/Limits/RecoverPeak.lean) · [核验记录](verification.json)

本页讨论[存在双拐点支撑周期](../AngleClass/README.zh.md)的闭合相似解。取最大应力 $H$、最小与最大应力之比 $b$，以及**完整闭合遍历**的转数 $m$ 和变号拐点总数 $N$。存在统一常数 $R,C>0$，当 $H\ge R$ 时，$m\ne0$ 且

$$
\left|H-\frac{N}{4\sqrt{3\pi/8}\,|m|}\right|\le C .
$$

因此对于转数为一且有 $2j$ 个拐点的无自交解，$H$ 与 $j/\sqrt{3\pi/2}$ 的差有界。重复覆盖同时增加拐点数与转数的绝对值，估计保持不变。这里证明了常数的存在性，没有给出可用于数值筛选的具体门槛。

## 单个支撑周期

令 $P$ 为 [Lean 四次振子](../../SolitonClassification/Limits/Oval.lean)的周期，$\omega=\sqrt{\gamma/3}$。设恰含两个变号拐点的一段支撑周期的实际弧长为 $\ell$，实转角为 $\alpha$。当峰值应力充分大时，可以用同一个常数 $C$ 控制

$$
\left|\frac{\ell}{\sqrt H}-\frac{\sqrt2P}{H}\right|\le \frac{C}{H^2},
\qquad
\left||\alpha|-\frac{\sqrt2P\omega}{H}\right|\le\frac{C}{H^2},
\qquad
|b-1|\le\frac C H.
$$

两个符号分支共用这些估计。振子归一化由 $\sqrt2P\omega\sqrt{3\pi/8}=\pi$ 固定，见[常数恒等式](../../SolitonClassification/Limits/PeakByCounts.lean)。

## 应力极值可以随参数移动

[解析分支](../CycleGraph/README.zh.md)按截面应力定标，而 $H$ 在曲线上取最大值。先用连续周期函数的一致范数控制[任意两个移动相位](../../SolitonClassification/Limits/UniformParameter.lean)，再把[应力最大和最小的位置](../../SolitonClassification/Limits/StressCoordinates.lean)代入。因此无须假设极值点唯一或可微。[转角反演](../../SolitonClassification/Limits/RecoverPeak.lean)给出 $H=\sqrt2P\omega/|\alpha|+O(1)$。完整闭合周期含 $N/2$ 个支撑周期，总转角是 $2\pi m$，代入即得计数公式。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.ShortLawAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 558 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/ShortLawAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 2484 个声明，其中 1929 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
