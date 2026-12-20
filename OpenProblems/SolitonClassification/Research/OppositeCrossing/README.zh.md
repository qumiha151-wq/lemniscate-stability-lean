# 相反相位附近的唯一横截交点

[`Series.opposite_isolated`](../../SolitonClassification/Sheets/OppositeIntersection.lean) 在实际闭合轨道序列上验证相差半个周期的局部结论。长段返回两次后恰多走一个完整波。两处取样都可以在出发截面之后移动任意整波数，只需相应慢时间收敛。

在零点附近任意给定的小邻域里，都能取固定区间，使充分靠后的两段放大弧有且只有一个交点，行列式不为零。这里用统一坐标，第二段采用反向参数。回到原始轮廓还需扣除相同的整周方向角。

## 如何控制平行切线

用第一段零点处的应力方向作参考，令 $H=A^2$，$\varepsilon=1/H$，$B=\sqrt{2}/\sqrt{w}$。

1. [`Located.angular`](../../SolitonClassification/Sheets/CenterAngle.lean) 和 [`focused_of_second`](../../SolitonClassification/Sheets/ResolvingContact.lean) 证明，两段的方向差在相位趋于零时都满足 $H\sin(\delta)\to0$。这里用到了完整慢状态的二阶比较。
2. [`exact_speed`](../../SolitonClassification/Sheets/LeadingQuadratic.lean) 给出精确分解 $X'(t)=P(t)t^2+\varepsilon Q(t)$。当 $H\to\infty$ 且 $t\to0$ 时，$P\to B$，$Q\to0$，另一个方向的导数趋于 $B$。在 $t=0$ 处用导数延拓差商。
3. [`Located.controls`](../../SolitonClassification/Sheets/NearInflection.lean) 对两种方向统一取 $c=B/12$ 和 $C=2B$。[`Pairing.opens`](../../SolitonClassification/Sheets/OpposingArcs.lean) 给出[位置差](../SignedSeparation/README.zh.md)的非零系数，于是可以直接使用[割线判据](../GraphCrossing/README.zh.md)。

这个局部论证不需要为交点解三次方程，也没有用到旋转率的指数估计。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Sheets.OppositeCrossingAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1559 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Sheets/OppositeCrossingAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets` 中 789 个声明，其中 546 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
