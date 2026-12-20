# 最小应力趋于零时的校正方程

考虑一般支撑周期，允许生成元含有旋转项。设最大应力为 $H$，最小相对应力为 $m>0$，记 $\nu=\sqrt m$、$\varepsilon=1/H$。研究稿第三节要排除的中间尺度满足

$$
\nu\to0,\qquad \varepsilon/\nu^3\to0.
$$

[`Intermediate.pitch`](../../SolitonClassification/Gap/IntermediateScale.lean) 从旋转与膨胀系数之比的全局衰减估计推出 $|b|/\nu\to0$。[`Intermediate.charts`](../../SolitonClassification/Gap/VariableFloor.lean) 直接验证这个变化的下界足以构造严格递增的全局相位。

## 四个精确导数

用 $\sigma$ 表示满足 $d\sigma=dt/\sqrt w$ 的时间，$w$ 为相对应力。令 $x,y$ 为载荷沿应力方向、法向的分量再除以 $\sqrt w$。在旋转项仍保留时，用一阶周期原函数定义 $\bar x,\bar y,\bar w,\bar\psi$。它们满足

$$
\begin{aligned}
\bar x' &= a\gamma+(x^2-y^2)/3 +(\varepsilon/w) R_x,\\
\bar y' &= b\gamma+2xy/3 +(\varepsilon/w) R_y,\\
\bar w' &= -2wx/3 +\varepsilon R_w,\\
\bar\psi' &= -y/3 +(\varepsilon/w)R_\psi .
\end{aligned}
$$

余项有[显式公式](../../SolitonClassification/Gap/CorrectedFlow.lean)。[`SupportData`](../../SolitonClassification/Gap/SupportData.lean) 在原参数上记录全部四个导数，保留共同的正时间因子。这里的 $b\gamma$ 后续可用周期性控制。

## 周期与转角

[`unwrapped`](../../SolitonClassification/Gap/UnwrappedTurn.lean) 由连续的实值角度恢复总转角。[`Repeats.corrected`](../../SolitonClassification/Gap/FlowReturn.lean) 证明三个状态量仍然周期，$\bar\psi$ 的增量恰为原支撑的总转角。此处不要求位置闭合。

[`Support.extreme`](../../SolitonClassification/Gap/LiveSupport.lean) 证明每个所选支撑周期内都能取到全局最大和最小应力。以上结论为[圆周漂移计算](../CircleReduction/README.zh.md)提供实际方程，还需要控制整个周期内的累积误差。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Gap.DrivenFlowAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1663 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Gap/DrivenFlowAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Gap` 中 303 个声明，其中 210 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
