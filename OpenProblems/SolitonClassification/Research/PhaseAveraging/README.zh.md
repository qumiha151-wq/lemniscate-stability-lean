# 包含换向点的相位极限

在 $0<b<2/\gamma$ 固定时，[`Run.phase_limit`](../../SolitonClassification/Ray/PhaseLimit.lean) 证明

$$
\frac{\phi(t)-\mathrm{crest}}{R^6}\longrightarrow
B(t)=\int_0^t\frac{\sqrt{2w_0(s)}}2\,ds,\qquad
w_0(s)=\frac{2s-\gamma s^2}{3}
$$

对 $0\le t\le b$ 和所有达标轨道一致成立。公式使用仓库的振子周期 `cycle` 与[正峰值原点](../PhaseLift/README.zh.md)。[`Run.increasing`](../../SolitonClassification/Ray/PhaseLimit.lean) 还证明了对所有充分大的 $R$，相位在任意固定的正时间紧子区间上严格递增。

## 起点处的误差

[`Run.clock_estimate`](../../SolitonClassification/Ray/ClockRemainder.lean) 用 $d=q^2/240$ 和 $w=|S|/R^6$ 得到

$$
\left|\frac{\phi'(t)}{R^6}-\frac{\sqrt{2w(t)}}{2}\right|
\le\frac{2+b}{2dR^2}.
$$

这里利用了换向段的正下界 $w>d/R^4$。虽然 $w_0(0)=0$，速度误差仍在闭区间上统一趋零。结合回程应力公式，得到[速度一致收敛](../../SolitonClassification/Ray/ClockLimit.lean)。再利用[有界初相和积分比较](../../SolitonClassification/Ray/NormalizedPhase.lean)即得相位极限。

[`mass_strict`](../../SolitonClassification/Ray/PhaseMass.lean) 证明 $B$ 在 $[0,2/\gamma]$ 上严格递增。这为把相位固定到整数个周期提供了两侧的符号界。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.PhaseAveragingAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 420 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/PhaseAveragingAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 925 个声明，其中 650 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
