# 旋转系数、应力峰值与中心交角

[`Family.sharp_pitch` 和 `Family.angle_limit`](../../SolitonClassification/Spiral/SharpRotation.lean) · [旋转解的分步证明](../RotatingFamily/README.zh.md)

每个充分大的编号任选一个射击解。记 `P` 为振子周期，`γ` 为归一化振子的均值，`b` 为膨胀系数等于 1 时的旋转系数。取两倍目标回返弧长为周期 `L`，用 `A²` 表示全周期的应力最大模。

## 极限与根的选取无关

[回返时间和转速](../../SolitonClassification/Spiral/ShootingLimits.lean)　在紧参数盒内，任何聚点都必须使两个极限投影为零。纵向投影先定出时间，再由横向偏移定出旋转量。因此

$$ \tau \longrightarrow 1/\gamma,\qquad
 bR^2 \longrightarrow -\frac{4\sqrt{3\gamma}}{\pi}C_{\rm f},\qquad
 \frac{(n+1)P}{2R^6}\longrightarrow \mathcal A(1/\gamma). $$

`C_f` 是[入射轨道的偏移](../UniversalOffset/README.zh.md)，满足 `C_f≤−1/100`，与出发截面的选择无关。

[应力与长度](../../SolitonClassification/Spiral/RotatingPeak.lean)　中心对称性把最大值问题化到前半周期。出发段的归一化应力趋于零，回返段的应力模一致趋于抛物线，端点趋于顶点。于是 `A/R³→1/√(3γ)`，并且

$$ A\to\infty,\qquad
 \frac{L}{A}\to2\sqrt{3\gamma}(1+1/\gamma),\qquad
 \frac{2(n+1)}{A^2}\to\sqrt{3\pi/8}. $$

[旋转首项与交角](../../SolitonClassification/Spiral/SharpRotation.lean)　把尺度 `R` 消去就得到

$$ b A^{2/3}\ \longrightarrow\ -\frac{4(3\gamma)^{1/6}}{\pi} C_{\rm f}>0. $$

在中心拐点，应力垂直于切线。终端应力的归一化极限是严格负的实数，起点切向为实轴正方向，因此两条切线的锐角或直角趋于 `π/2`，从某个编号起总是横截相交。

这里的 `n` 为射击编号。排除额外的中心相交和核实实际曲率零点数是两个独立步骤。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.SharpRotationAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1524 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/SharpRotationAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 1331 个声明，其中 1001 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
