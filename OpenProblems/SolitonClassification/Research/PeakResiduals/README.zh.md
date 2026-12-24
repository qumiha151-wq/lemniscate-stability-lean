# 从应力极大点到两侧的振荡误差

[`slow_residuals`](../../SolitonClassification/Excess/PeakResiduals.lean) · [证明索引](../LengthExcess/README.zh.md) · [有限应力下的余项](../HighStress/ClosedPeriodRemainders.md)

记 $h=A^2$ 为应力的最大值，$\omega=\omega_0$，$D=3\omega$，$\varepsilon=\sqrt2\,\omega/h$。从极大点沿任一侧前进，以应力方向为实轴。按方向调整位置符号后，记 $Y,W$ 为缩放后的位置和应力，$d$ 为复生成元。设

$$
 r=\sqrt{\|W\|},\qquad U=Y/D,\quad V=W/r,\qquad
 \frac{dt}{dx}=\frac{\max(\kappa,r)}{\omega},\quad t(0)=0.
$$

这里 $t$ 是弧长除以 $A$。正数 $\kappa\le1$ 保证换元在整条曲线上有定义。取 $0<X<\pi/2$，假定在 $[0,X]$ 上 $r\ge\kappa$ 且 $r\ge\cos(x)/2$。

存在与曲线、端点和方向无关的 $M\ge1$，可构造修正后的 $U_1,V_1$ 使得

$$
 \|U_1-U\|\le \frac{M\varepsilon}{\cos x},\qquad
 \|V_1-V\|,\ \|U_1'-V\|\le\frac{M\varepsilon}{\cos^2x},\qquad
 \|V_1'+dU\|\le\frac{M\varepsilon}{\cos^3x}.
$$

[换元](../../SolitonClassification/Excess/PeakClock.lean)在上述区间满足精确的 $dt/dx=r/\omega$。[相位方程](../../SolitonClassification/Excess/HarmonicRates.lean)把快振荡分离出来。去掉分母后，余项是九个有界复变量的连续函数，紧致性给出统一常数。位置比动量少损失一个余弦因子，这一点在靠近两端时尤其重要。区间能延伸到多远仍需单独证明。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Excess.PeakResidualsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1538 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Excess/PeakResidualsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Excess` 中 817 个声明，其中 583 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
