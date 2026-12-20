# 实际弧段的极限与普通交点

取振子零点为相位原点。将位置差放大 $H=A^2$ 倍，转到固定的参考方向并除以相似变换系数 $a+ib$。再按振子起始速度统一横向坐标的正方向。设 $w>0$ 是取样处的极限相对应力，$B=\sqrt{2}/\sqrt w$。

[`Located.motion`](../../SolitonClassification/Sheets/LanePositions.lean) 证明，从原点到相位 $s$ 的两坐标增量和对应速度分别趋于

$$B\left(\int_0^s M(u)^2\,du,\ M(s)\right),\qquad B\big(M(s)^2,V(s)\big).$$

这里 $M$ 是归一化振子，$V=M'$。每个有限相位附近都允许取样相位随序列移动。

## 证明和适用范围

* [`Series.response_at`](../../SolitonClassification/Sheets/PhaseConvergence.lean) 将移动相位放在固定区间内部，通过微分方程解的连续性控制整个慢状态。
* [`magnified_d`](../../SolitonClassification/Sheets/MagnifiedArc.lean) 从实际曲线求出精确导数。除去相似系数后，只要参考方向趋于取样处应力方向即可得[速度极限](../../SolitonClassification/Sheets/LaneLimits.lean)。
* [`primitive_limit`](../../SolitonClassification/Sheets/PrimitiveLimit.lean) 把速度极限积分成位移极限。[`Centered.pair`](../../SolitonClassification/Sheets/PairedProfile.lean) 反向参数化第二支，保留起点间的相对位移。

[`ordinary_crossing`](../../SolitonClassification/Sheets/OrdinaryCrossing.lean) 证明，若第二支起始横坐标相对第一支趋于 $B(r-\tfrac12)P\gamma$，另一坐标差趋于零，且 $0<r<1$、$r\ne1/2$，则在[候选点](../CellGeometry/README.zh.md)附近恰有一个横截交点。这里仍需从长段返回推出两支的相对位移。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Sheets.ArcConvergenceAudit`。本组 19 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1550 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Sheets/ArcConvergenceAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets` 中 727 个声明，其中 498 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
