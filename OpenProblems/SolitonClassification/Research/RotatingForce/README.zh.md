# 旋转外力的精确消去

记 $D=a+ib$、$z=x+iy$、$P=e^{2i\psi}$，$w$ 是归一化应力。将[原有二阶校正能量](../../SolitonClassification/Limits/CorrectedSquare.lean)记为 $E$。下述公式对两种归一化 $a=1$ 或 $a^2+b^2=1$ 都适用。

## 导数恒等式

先取 $DE-(D-1)Pwz^2$。[旋转平方的导数](../../SolitonClassification/Gap/RotatingSquare.lean)恰好抵消[最高阶外力](../../SolitonClassification/Gap/CancelLeading.lean)。余下的一阶外力由四个周期函数线性组合而成。用[反射与半周期平移](../../SolitonClassification/Gap/DrivenParity.lean)分别证明其均值为零，得到[周期原函数](../../SolitonClassification/Gap/PitchWave.lean) $F$。

再定义

$$
E_* = DE-(D-1)Pwz^2-DP\frac{\varepsilon^2}{w}F.
$$

[`Support.perturbed_d`](../../SolitonClassification/Gap/DrivenEnergy.lean) 给出精确公式

$$
\frac{dE_*}{dt}=\sigma DP\frac{\varepsilon^2}{w}\left(S_2+\mathcal R_b\right),
\qquad |\mathcal R_b|\le C |b|(1+|x|+|y|).
$$

这里 $\sigma$ 是正的时间换元因子，$S_2$ 是[已知平均值的二阶振荡项](../../SolitonClassification/Limits/ResidualMean.lean)。[`driven_remainder`](../../SolitonClassification/Gap/PitchRemainder.lean) 中的常数统一适用于所有支撑和所有观测点。取 $b=0$ 时旋转误差直接为零。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Gap.RotatingForceAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1733 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Gap/RotatingForceAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Gap` 中 940 个声明，其中 719 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
