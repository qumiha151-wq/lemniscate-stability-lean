# 固定半轴上时间方程的加权右逆

[主定理](../../LengthGrowth/ActualFlow/RowsMaximal.lean) `exists_weighted_inverse` 完成[研究稿](LogarithmicClosedFlow.md)式（8）的固定半轴线性问题。它与轮廓的存在性合在一起，使用同一条定态曲率曲线 $U$ 以及它的实际线性化 $A$。

令 $H=L^2((0,\infty)_s;\mathbb C)$，$D$ 为[带两条边界条件的四阶空间](CompactPerturbation.md)，$J$ 为零阶取值。给定任意 $\varepsilon>0$，可以找到 $0<\eta<\min(\varepsilon,1/8)$ 和一个有界实线性解算子。对任意实外力 $f$，若 $g(t)=e^{\eta t}f(t)\in L^2((0,\infty)_t;H)$，该算子给出实解 $u$，使

$$
 (Ju)_t-Au=f,\qquad
 u(t,0)=u_{ss}(t,0)=0,
$$

$$
 \|e^{\eta t}u\|_{L^2_tD}+
 \|e^{\eta t}(Ju)_t\|_{L^2_tH}
 \le C_\eta\|g\|_{L^2_tH}.
$$

方程按时间弱导数理解，空间边界条件对几乎所有正时间成立。没有规定时间零点的初值，因而这里主张右逆的存在性，不主张初值问题的唯一性。

## 三步构造

1. 把加权外力 $g$ [等距地补零](../../LengthGrowth/ActualFlow/RowsExtension.lean)到全时间轴。在时间频率 $\xi$ 处，取 $z=-\eta+2\pi i\xi$。使用[整条竖线上的估计](ResolventLines.md)求解

$$
 (zJ-A)\widehat p(\xi)=\widehat g(\xi).
$$

[乘子定理](../../LengthGrowth/ActualFlow/RowsMultiplier.lean)和[逐频率解](../../LengthGrowth/ActualFlow/RowsFrequencyLift.lean)把这一操作实现为有界线性映射。这里 $D$ 的范数是五个分量范数的最大值。[Hilbert 空间表示](../../LengthGrowth/ActualFlow/RowsHilbert.lean)把它换成平方和的平方根，两个范数之比至多为 $\sqrt5$。

2. 只在时间变量作傅里叶反演。为避免假设 $p$ 逐点可微，用[测试函数配对](../../LengthGrowth/ActualFlow/RowsPair.lean)把导数移到光滑紧支撑测试函数上。[反演证明](../../LengthGrowth/ActualFlow/RowsFourier.lean)得到

$$
 (Jp)_t=g+Ap+\eta Jp.
$$

[实部投影](../../LengthGrowth/ActualFlow/RowsReality.lean)与 $A$ 交换，包括三角积分核的一项。因此对实输入可以直接取 $p$ 的实部。

3. 令 $u=e^{-\eta t}p$。用 $e^{-\eta t}\varphi$ 作[测试函数](../../LengthGrowth/ActualFlow/RowsWeightTime.lean)消去平移项，再把解限制到正时间。导数的实质表达式为 $v=e^{-\eta t}(g+Ap)$。在[精确定义](../../LengthGrowth/ActualFlow/RowsPositive.lean)中，输入为 $g$，有界映射返回全时间轴上的 $p$。`recover` 给出所需的 $u$，`WeightedSolution` 同时给出 $v$ 的弱导数恒等式、测试积分的可积性、正时间方程及两项加权范数界。只有外力在负时间补零，解可以有非零初值。

## Scope of the theorem

The weighted right inverse solves the linear evolution on the fixed spatial half-line for real data. It allows unstable modes and does not prescribe an initial condition. The spatial resolvent was obtained using exponentials and energy estimates. Fourier inversion in this step is solely in the time variable. The estimates on moving intervals, nonlinear correction and closed-curve reconstruction in later sections remain separate obligations.

[Verification record](WeightedInverseVerification.json)
