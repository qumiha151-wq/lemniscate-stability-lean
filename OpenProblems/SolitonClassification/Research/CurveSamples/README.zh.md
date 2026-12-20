# 实际曲线的取样与横截性

设 $g$ 是高应力下的相位坐标，$r$ 是任选的应力角原点。把取样时刻 $t$ 的状态写为 $((x,y),w,\psi)$。定义

$$Z=(x+iy)\sqrt w\,e^{i\psi}.$$

[`frame_read`](../../SolitonClassification/Sheets/PlaneProjection.lean) 证明 $Z$ 等于原曲线对应位置 $X/A$ 乘以一个固定的非零复数。它与取样时刻无关。

## 从取样结果回到原曲线

- [`draw_eq`](../../SolitonClassification/Sheets/Coincidences.lean) 证明取样图上的两点重合，当且仅当相应的原曲线位置重合。相位到弧长的变换严格递增、满射，并将一个几何周期对应到一个几何周期。
- [`transverse_iff`](../../SolitonClassification/Sheets/PhysicalCrossing.lean) 用两向量行列式验证横截性。取样后的行列式多出两个正的时间导数和固定复数模长的平方。
- [`frame_period`](../../SolitonClassification/Sheets/ChartFrame.lean) 证明走完一圈后的应力角增加量等于总转角。等式在实数上成立，保留了转数信息。

## 两种时间尺度

[`actual_solution`](../../SolitonClassification/Sheets/SegmentSolution.lean) 给出同一个微分方程。对整数个振荡，用 [`whole_solution`](../../SolitonClassification/Sheets/WholeSamples.lean) 连接[光滑返回映射](../LiftedReturn/README.zh.md)。对长度固定的相位区间，用 [`window_end`](../../SolitonClassification/Sheets/WindowSolution.lean) 连接[局部位移](../TwoLaunches/README.zh.md)。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Sheets.CurveSamplesAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1470 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Sheets/CurveSamplesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets` 中 151 个声明，其中 104 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
