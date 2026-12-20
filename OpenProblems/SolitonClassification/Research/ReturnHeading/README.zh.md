# 回程的实值应力角

[`Run.uniform_angle`](../../SolitonClassification/Ray/LiftedReturn.lean) 证明对任意 $0<a\le b<2/\gamma$，有

$$
\sup_{a\le t\le b}|\psi(t)-\beta-\pi|\longrightarrow0 .
$$

这是实数上的角度收敛，对达标轨道一致成立。它排除了方向相同但额外绕转整圈的可能。

## 如何选择分支

在 $s=R^3(1+t)$ 处，用实值切向角定义

$$
\psi(t)=\theta(s)+\arcsin(v(s)/|S(s)|).
$$

由于应力的切向分量是 $k^2/2\ge0$，这个角的单位方向就是应力方向。应力非零时，[角度连续](../../SolitonClassification/Ray/RealHeading.lean)。

1. 在换向段，负投影和位置误差界给出[方向间距](../../SolitonClassification/Ray/DirectionGap.lean) $|S/|S|-e_\beta|>1/2$。又因 $v(R^3)>0$，并且去程的角度始终很小，[初始角差](../../SolitonClassification/Ray/InitialLift.lean)落在 $(0,2\pi)$ 内。
2. 换向之后，在紧的正应力区间上，方向一致接近 $-e_\beta$。于是整个 $[0,b]$ 上应力方向都不可能等于 $e_\beta$。[介值定理](../../SolitonClassification/Ray/NoExtraTurn.lean)保证 $\psi-\beta$ 仍留在同一个区间。
3. 结合[回程公式](../ReturnLimit/README.zh.md)和已有的[角度提升引理](../../SolitonClassification/Limits/LiftConvergence.lean)，得到实值的 $\pi$ 极限。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.ReturnHeadingAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 407 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/ReturnHeadingAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 854 个声明，其中 591 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
