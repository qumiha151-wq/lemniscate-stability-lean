# 在每个内部时刻识别空间导数与能量

[相位坐标原稿](../LongChords/PhaseCoordinates.md) · [方程与弱恒等式](../PhaseBalance/README.zh.md) · [Lean 证明](../../LengthGrowth/LongChords/PhaseContinuity.lean)

在一个紧时间区间内，取相位方程弱解 $X$。`Time.Regular` 要求位置在每个空间点关于时间连续，且正则时刻上 $2X_{aa}$ 的各分量平方积分受时间可积函数控制。`Time.Annulus` 把速度上下界写成 $0<c\le |X_a|\le d$。

## 导数的连续性

先在满测集上的每个坐标分别记 $U=X_a$，$N$ 为可积控制函数的原函数。由平方范数的极化恒等式和分部积分，对 $\int U^2$ 使用时间分割估计。在 $s,t$ 间选一个正则时刻，使其控制函数值不超过区间平均值的两倍。两端分别与该点比较，得到
$$
  \int |U(s)-U(t)|^2\le48|N(s)-N(t)|.
$$
[`Time.Spatial.modulus` 和 `Time.Clock.complete`](../../LengthGrowth/LongChords/PhaseModulus.lean) 给出这个估计及连续延拓。`Time.Spatial.strong` 对每个子区间积分，通过位置的端点差识别延拓。`Time.Motion.strong` 最终给出真正取值于 Lean 的 `Lp ℝ 2` 的连续函数，在每个时刻都与位置的空间导数几乎处处相等。

## 每个时刻的积分

任取时刻，从正则集选取趋近它的序列。对两个坐标依次取子列，在空间上几乎处处收敛。速度的正下界和有限上界保留下来，支配收敛同时适用于速度和倒数。`Time.Motion.physical` 证明
$$
 M(t)=\int_0^P |X_a(t)|^{-1}\,da,\qquad
 \ell(t)=b^{-1}\int_0^P |X_a(t)|\,da
$$
本身是绝对连续函数，满足前一节的几乎处处导数公式和严格单调性。这里的 $X$ 是有效方程的位置。有限频率曲线的长度收敛还需要单独的恢复估计。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PhaseContinuityAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 175 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PhaseContinuityAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 265 个声明，其中 169 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
