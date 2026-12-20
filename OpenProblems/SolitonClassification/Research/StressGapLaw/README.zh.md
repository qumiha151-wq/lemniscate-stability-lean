# 有界转角的应力间隙

设 $S=(k^2/2)T+k_s N$，记 $H=\max|S|$，$m=\min|S|/H$，$\varepsilon=1/H$。在归一化 $a^2+b^2=1$ 或 $a=1$ 下，对每个转角上界 $B$，存在 $\eta,K>0$，使每个满足 $|\alpha|\le B$、$\alpha\in\pi\mathbb Z$ 的周期支撑都满足

$$
m\ge\eta\quad\text{或}\quad m\le K\varepsilon^{2/3}.
$$

[`stress_threshold`](../../SolitonClassification/Gap/StressThreshold.lean) 直接给出[研究稿](../HighStress/StressGap.md)的公式（1）。结论对全部应力尺度成立，无需限制拐点数或曲线长度。

## 对闭曲线的含义

对给定的 $B$，在任意空间尺度下存在统一的 $\eta,C>0$。若闭曲线满足带膨胀系数 $a$、旋转和平移的相似方程，曲率非常数且总转角的绝对值至多为 $B$，则

$$
\min |S|\ge\eta\max|S|
\quad\text{或}\quad
(\min |S|)^3\le C a\max |S|.
$$

[`closed_stress_gap`](../../SolitonClassification/Gap/ClosedStressGap.lean) 直接使用弧长参数曲线。[切向量闭合](../../SolitonClassification/Gap/ClosedQuantization.lean)给出整圈条件。只重复支撑数据时，见[`invariant_gap`](../../SolitonClassification/Gap/InvariantGap.lean)。转角为零时可[无条件取第二项](../ZeroTurnBound/README.zh.md)。

[最近半周的精确偏差](../AngleGap/README.zh.md)给出转角的实数渐近式和偏差方向。

## 证明的关键

反设 $m\to0$ 而 $H^2m^3\to\infty$。令 $\lambda=\varepsilon^2/m^2$。对任意有界转角序列，[`Intermediate.drift_law`](../../SolitonClassification/Gap/ReturnQuotient.lean) 给出

$$
\frac{e^{2i\alpha}-1}{\lambda\alpha}
\longrightarrow i\frac{3\beta}{8},\qquad
\beta=\frac{23}{36}-\frac74\gamma^2>0 .
$$

[极限圆方程](../AngularDriftLaw/README.zh.md)与[三次校正](../ThirdHarmonicLaw/README.zh.md)先给出[逐点漂移](../MeasuredDrift/README.zh.md)。[复数增量比较](../../SolitonClassification/Gap/ComplexComparison.lean)将投影中的能量换成[同一个起点值](../../SolitonClassification/Gap/FrozenProjection.lean)。再用[周期端点恒等式](../../SolitonClassification/Gap/NetDrift.lean)，其误差含有因子 $|\alpha|$，约去后得到上述极限。整数半周会使分子为零，与极限非零矛盾。

[`stress_gap` 与 `stress_gap_eventual`](../../SolitonClassification/Gap/StressGap.lean) 分别给出统一常数和退化序列上的估计。这条定理容许最小应力进入小应力区，不能据此断言它精确等于零。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Gap.StressGapLawAudit`。本组 14 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1765 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Gap/StressGapLawAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Gap` 中 1215 个声明，其中 946 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
