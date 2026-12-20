# 三种形状的整圈极限

固定绝对绕数 $N\ge1$ 和最小相对应力下界 $0<\delta<t_*^2$。先固定充分大的 $A_0$。当与 $N$ 互素的拐点半数 $M$ 趋于无穷时，$A\ge A_0$ 的三种镜面对称代表中，一种趋于圆，另两种趋于同一个轴比为 $t_*$ 的椭圆。[`three_limits`](../../SolitonClassification/Cycles/GeometricLimits.lean) 同时给出形状集合、基数 3、三个代表的分类与误差。这里的 $A_0$ 可以独立于误差容限选择。

## 怎样比较两条曲线

把相似中心移到原点，从最大应力点出发，将第 $t$ 圈处的位置除以 $A$，再把起点的应力方向转到正实轴。总转角为负时再取复共轭。[`fullLap`](../../SolitonClassification/Cycles/LapLimit.lean) 中 $0\le t\le1$ 对应整个几何周期。

标准曲线为 $(D\sin\theta,-Da\cos\theta)$，角度由[同一条弧长公式](../../SolitonClassification/Cycles/StandardAngle.lean)反解，一圈参数内绕行 $N$ 次。[`on_circle` 和 `different_images`](../../SolitonClassification/Cycles/TwoOutlines.lean) 验证 $a=1$ 时半径恒为 $D$，并区分两个极限图像。

- [`NearOutline`](../../SolitonClassification/Cycles/OrientationLimit.lean) 同时控制归一化长度、所有实参数上的位置误差和图像的 Hausdorff 距离。方向由带符号的总转角确定。
- [`Fit`](../../SolitonClassification/Cycles/ScaleFit.lean) 还控制归一化能量与拐点密度 $2M/A^2$。对轴比 $a$，密度趋于 $2N(1+a^2)\kappa_*$。

## 为什么固定门槛就够

先证明 $A$ 充分大时的统一估计。再用误差容限 1 给出 $2M/A^2$ 的统一上界。因此在同一固定门槛以上，$M$ 足够大就迫使 $A$ 超过任意预定值。[`many_waves`](../../SolitonClassification/Cycles/ManyWaves.lean) 与 [`fit_by_count`](../../SolitonClassification/Cycles/CountLimit.lean) 完成这一步。单个轮廓的估计不要求镜面对称，三类穷尽性沿用[镜面对称分类](../ThreeShapes/README.zh.md)。

这里证明位置的一致收敛。快速振荡的切向量没有包含在收敛结论内。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Cycles.WholeOutlineAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1419 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Cycles/WholeOutlineAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Cycles` 中 297 个声明，其中 215 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
