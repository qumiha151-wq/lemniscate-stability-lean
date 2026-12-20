# 同时满足三个末端条件的轨道

[`trips`](../../SolitonClassification/Ray/ReturnTrip.lean) 证明，对每个固定 $0<q\le10^{-13}$，存在 $c>0$，使得对所有充分大的整数 $n$，都能找到一条满足长径向段条件的轨道和时刻

$$
\frac{1}{2\gamma}\le t\le\frac{3}{2\gamma}
$$

使得

$$
\psi(t)=\pi,\qquad \phi(t)=\mathrm{crest}+n\,\mathrm{cycle},\qquad
\operatorname{Re}Y(t)=0 .
$$

这里 $Y(t)=X(R^3(1+t))/R^3$。前两个条件固定应力的实值方向与振子的正峰，第三个条件把端点放在竖直轴上。

## 四个自由参数

主方程要求长弧在换向时达到 $u(R)=q$。只在主方程达标的参数闭集上施加另外三个方程。

| 参数 | 要检验的量 | 两侧符号的来源 |
| --- | --- | --- |
| 初始曲率 | 首次触边时的 $u-q$ | [增长方向与停留时间](../RadialArcs/README.zh.md) |
| 初始法向支撑量 | $\pi-\psi(t)$ | [中部角度余量](../RayWeights/README.zh.md)与[实值极限](../ReturnHeading/README.zh.md) |
| 径向尺度 $R$ | $\phi(t)-\mathrm{crest}-n\,\mathrm{cycle}$ | [相位积分界](../PhaseAveraging/README.zh.md) |
| 回程时刻 $t$ | $-\operatorname{Re}Y(t)$ | [回程位置公式](../ReturnLimit/README.zh.md) |

[`Run.ready_after`](../../SolitonClassification/Ray/ShootingBounds.lean) 把各个估计放在同一个时间区间上。[`Design.rectangles`](../../SolitonClassification/Ray/ParameterRectangle.lean) 对每个充分大的整数选取参数盒。由[观测量连续性](../../SolitonClassification/Ray/ParameterContinuity.lean)、[闭集上的读数](../../SolitonClassification/Ray/MarkedParameters.lean)和[相对面上的严格符号](../../SolitonClassification/Ray/RectangleFaces.lean)，[`Rect.solve`](../../SolitonClassification/Ray/EndpointZero.lean) 得到四个条件的公共零点。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.MatchedShotsAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 430 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/MatchedShotsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 1064 个声明，其中 732 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
