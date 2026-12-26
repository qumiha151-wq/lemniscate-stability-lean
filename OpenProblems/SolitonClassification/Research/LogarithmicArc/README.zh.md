# 穿过应力极大点的弧长对数项

[`Critical.span_asymptotic` 与 `Critical.fits`](../../SolitonClassification/Excess/LogarithmicArc.lean) · [有限误差](../../SolitonClassification/Excess/CentralTime.lean) · [证明索引](../LengthExcess/README.zh.md)

设 $A\to\infty$，$L/A\to\Lambda_*$。沿用[两侧截点](../PeakCuts/README.zh.md)的记号，取充分大的固定 $C$，$\delta=A^{-2/3}$。以 $T$ 表示经过应力极大点、连接这两个截点的弧长除以 $A$。令 $v$ 为极大点归一化位置的虚部。Lean 证明

$$
 \left|\omega T-2-\frac23\big(v^2+(\pi b/4)^2\big)\log A\right|
 \le 24000 C^3\delta^2 .
$$

因此这段弧最终短于一个周期，且

$$
 \lim\frac{T-2/\omega}{\delta^2\log A}=\frac{2c_*^2}{3\omega}>0 .
$$

## 对数项的来源

对每一侧，以 $Z$ 表示已按方向调整的初值。写 $H=\cos x-\operatorname{Re}Z\sin x$、$w=\operatorname{Im}Z+\pi b/4$。试探动量 $n_1$ 的实部恰好为 $H$。由

$$
 (\|n_1\|-H)(\|n_1\|+H)=(\operatorname{Im}n_1)^2
$$

和[平方差估计](../../SolitonClassification/Excess/SecantExpansion.lean)，可直接提取 $w^2/(2\cos x)$。余项的大小至多为 $1000C^3\delta^2+9000C^3\delta^3/\cos^2x$，积分后为二阶。正割的原函数是 $\log(1+\sin x)-\log(\cos x)$。两侧相加，实部的一次项抵消，两个 $w^2$ 的平均值恰是 $v^2+(\pi b/4)^2$。

本页的极限针对中间弧。推到整个周期还要估计互补弧的长度。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Excess.LogarithmicArcAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1546 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Excess/LogarithmicArcAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Excess` 中 1076 个声明，其中 787 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
