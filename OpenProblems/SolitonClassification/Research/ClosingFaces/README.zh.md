# 相位、横向漂移和回返条件

[`PitchRange.uniform` 与 `Clear.pin`](../../SolitonClassification/Spiral/ClosingFaces.lean) · [旋转解的分步证明](../RotatingFamily/README.zh.md)

选择满足 `R→∞`，`bR²→B` 的任意出发弧序列，记慢时间为 `τ`。定义

$$ \mathcal A(\tau)=\frac12\int_0^\tau \sqrt{2w_0(v)}\,dv,\qquad
   w_0(v)=(2v-\gamma v^2)/3. $$

这里的相位 `φ` 采用仓库中 `M⁴+V²=1` 的振子归一化。它从上半支出发，每个半周期经过一个曲率零点。

* [横向误差](../../SolitonClassification/Spiral/TransferOffset.lean) 先固定快速时间，再让这个匹配时刻趋于无穷。由上一节的统一应力下界，扣除漂移后的横向量趋于 `C_f`。
* [相位极限](../../SolitonClassification/Spiral/RotatingClock.lean) 在 `[0,T]`、`0<T<2/γ` 上一致地有 `φ/R⁶→𝒜`。
* [漂移的平均值](../../SolitonClassification/Spiral/TransverseDrift.lean) 由 `M²−γ` 的有界周期原函数直接算出。以 `J` 表示[变换后的位置在应力正交方向上的分量乘以快速应力幅值的平方根](../StressMatching/README.zh.md)，则对于趋于任意内部时间 `τ` 的取值点，

$$ J\longrightarrow C_f+B\sqrt2\,\gamma\mathcal A(\tau). $$

  在中心时间 `τ=1/γ` 处，`√2 γ𝒜(τ)=π/(4√(3γ))`。这个表达式免去了对起点奇异积分的单独估计。

## 三个终端方程

[边界符号与几何解释](../../SolitonClassification/Spiral/ClosingFaces.lean) 取 `1/(2γ)≤τ≤3/(2γ)`。有一个固定的正转速参数区间，在两端 `J` 分别严格为负、为正。在时间的两个端点，沿应力方向的位置投影也分别严格为负、为正。整个区间上归一化相位均介于两个固定的正数之间。

若两个投影同时为零，且相位等于 `(n+1)` 个半周期，则曲线恰好回到中心，曲率也为零。这一步证明了边界条件和共同零点的含义，产生共同零点还需要连续性及多参数射击。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.ClosingFacesAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1498 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/ClosingFacesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 1124 个声明，其中 854 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
