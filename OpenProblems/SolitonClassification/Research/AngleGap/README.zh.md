# 最近半周的精确偏差

[应力间隙](../StressGapLaw/README.zh.md)排除了中间尺度上的整数半周返回。对同一尺度上转角有界的一般支撑，还可以精确计算转角偏差。令

$$
\varepsilon=H^{-1},\quad m=\frac{\min|S|}{H},\quad
n=\operatorname{round}(\alpha/\pi).
$$

当 $m>0$、$m\to0$、$\varepsilon/m^{3/2}\to0$ 时，最终 $n\alpha>0$，且

$$
\frac{\alpha/(n\pi)-1}{\varepsilon^2/m^2}
\longrightarrow
\frac{3}{16}\left(\frac{23}{36}-\frac74\gamma^2\right)>0.
$$

这就是[研究稿](../HighStress/StressGap.md)的公式（3）。[`Intermediate.angle_law`](../../SolitonClassification/Gap/AngleGapLaw.lean) 允许转角方向随序列改变。

## 统一版本

[`uniform_angle_law`](../../SolitonClassification/Gap/UniformHalfTurn.lean) 对任意正误差给出统一阈值。只要 $m$ 充分小、$H^2m^3$ 充分大且转角在给定界内，左端与极限常数的距离就小于该误差。同文件的 `strict_overshoot` 进一步给出 $0<|n\pi|<|\alpha|$。

## 从复数极限读出角度

令 $d=\alpha-n\pi$，则 $|2d|\le\pi$。用[反余弦](../../SolitonClassification/Gap/ClosestHalf.lean)从 $e^{2i\alpha}\to1$ 得到 $d\to0$。再用 $\sin(2d)=2d\,\operatorname{sinc}(2d)$ 将[虚部极限](../../SolitonClassification/Gap/SignedRelative.lean)转成 $d/\alpha$ 的渐近式。最后由 $n\pi/\alpha=1-d/\alpha\to1$ 得到[同号性和所需分母](../../SolitonClassification/Gap/NearestTurn.lean)。这也排除了最近整数反复取零的情形。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Gap.AngleGapAudit`。本组 7 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1771 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Gap/AngleGapAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Gap` 中 1286 个声明，其中 1006 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
