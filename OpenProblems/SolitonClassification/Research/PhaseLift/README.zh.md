# 实值振子相位

本节使用仓库的[振子坐标](../../SolitonClassification/Limits/Oval.lean) $M'=V,\ V'=-2M^3,\ M^4+V^2=1$。它与原稿中最大值为 $\sqrt2$ 的曲率振子相差一个固定缩放和相位原点。这里的相位周期为 `cycle`，正峰值位于 `crest`。

[`Run.exact_oval`](../../SolitonClassification/Ray/PhaseFloor.lean) 证明，在任意固定 $0<b<2/\gamma$ 上，当 $R$ 充分大时，整段 $0\le t\le b$ 上都有

$$
M(\phi(t))=\frac{K(t)}{\sqrt{2w(t)}},\qquad V(\phi(t))=\frac{J(t)}{w(t)} .
$$

这里 $w=|S|/R^6,\ K=k/R^3,\ J=v/R^6$，弧长为 $R^3(1+t)$。

## 相位的选择

- 在换向入口，$V>0$。用[上半支反函数](../../SolitonClassification/Ray/OvalOrigin.lean)选择有界、连续的初始相位。
- 相位速度的分母含 $w$。以 $d=q^2/(240R^4)$ 为下限，使用 $\max(d,w)$ 作[连续延拓](../../SolitonClassification/Ray/ContinuousClock.lean)。[`phaseRead_c`](../../SolitonClassification/Ray/PhaseParameters.lean) 证明带有可变终点的积分对输入数据联合连续。
- 换向段的增长估计和回程的正应力极限给出 $w>d$ 在整个区间上一致成立。因此实际轨道上的延拓速度就是原始相位速度。[微分方程唯一性](../../SolitonClassification/Ray/PhaseIdentity.lean)保证积分得到的实值相位精确恢复两个振子坐标。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.PhaseLiftAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 415 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/PhaseLiftAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 894 个声明，其中 622 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
