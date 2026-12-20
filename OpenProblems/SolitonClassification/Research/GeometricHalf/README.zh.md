# 半个几何周期的端点

取任一镜面对称闭曲线，在曲率为正的镜面点出发。设给定几何周期为 $L$，其中有 $2M$ 个拐点。无需先求出支撑函数的最小周期。

* [`Origin.identified`](../../SolitonClassification/Mirror/MarkRigidity.lean) 从镜面处的应力和归一化法向支撑恢复相似类。这里两者都是实测量。
* [`Origin.phase_section`](../../SolitonClassification/Mirror/CrestOrigin.lean) 确定初相位。[`Origin.half_time`](../../SolitonClassification/Mirror/HalfClock.lean) 证明相位走过 $M$ 个半波时，实际弧长恰好增加 $L/2$。该结论要求应力处处为正且相位时钟单调，具体见 `Chart` 与 `Runs`。
* [`Origin.hit`](../../SolitonClassification/Mirror/OppositeMark.lean) 证明对端仍为镜面点，横坐标为零。[`Origin.half_lift`](../../SolitonClassification/Mirror/HalfLift.lean) 证明应力方向的连续转角恰为全曲线切向总转角的一半。等式在实数上成立，保留完整绕数。

这一步给出了统一的端点条件。要用局部射击唯一性判定图像，还需验证整段微分方程和初始参数的范围。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Mirror.GeometricHalfAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1337 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Mirror/GeometricHalfAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Mirror` 中 692 个声明，其中 525 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
