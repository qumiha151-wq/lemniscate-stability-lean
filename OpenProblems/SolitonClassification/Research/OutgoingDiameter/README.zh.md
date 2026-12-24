# 出发段的一致极限

[`Far.segment` 和 `Far.no_stress`](../../SolitonClassification/Spiral/OutgoingDiameter.lean) · [旋转解的分步证明](../RotatingFamily/README.zh.md)

取任意一列[达到出发条件的解](../ShootingDeparture/README.zh.md)。固定启动参数，令 `R→∞`，`bR²→B`，其中 `R³` 为实际出发弧长，`B` 是任意实数。以初始切向为复平面的正实轴，记位置为 `X`，弹性应力为 `S=(k²/2)T+vN`。在整个 `0≤t≤1` 上一致地有

$$ X(R^3t)/R^3\longrightarrow t,\qquad S(R^3t)/R^6\longrightarrow0. $$

而且从某一项起，`0<s≤R³` 时都有 `X(s)≠0`。

## 证明中的三个估计

* [选中斜率和转角](../../SolitonClassification/Spiral/DepartureAngle.lean) 以 `m=max(|b|,|c|)` 及 `f(r,R)=exp((r⁴−R⁴)/4)` 记，有

$$ m\le 4|b|L^6 +24L^2q f(L,R). $$

  对任意 `L≤r≤R`，从中心到 `s=r³` 之间的每个切线转角的绝对值均不超过

$$ H(r)=Km(L^3+15)+96|b|\log r+15q f(r,R). $$

* [位置与轴向分量](../../SolitonClassification/Spiral/StraightDeparture.lean) 满足 `|X(s)−s|≤sH(r)` 和 `|G(r³)/r³−1|≤H(r)`。在指定尺度下，`H(R)→15q<1`，排除出发段的提前回返。
* [一致收敛](../../SolitonClassification/Spiral/OutgoingDiameter.lean) 在最后一个单位弧长之前，指数项至多为 `exp(−R/4)`。余下弧段用单位速度估计。应力则直接满足 `|S|≤2R²`。

所有估计同时适用于每个被选中的初始斜率。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.OutgoingDiameterAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1460 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/OutgoingDiameterAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 432 个声明，其中 319 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
