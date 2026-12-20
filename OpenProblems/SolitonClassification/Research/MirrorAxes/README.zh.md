# 四种镜面对称标记的端点方程

[`select_marks`](../../SolitonClassification/Mirror/MarkedSelection.lean) 同时处理任意正整数 $n$ 个四分之一周、两个轴端和两个方向。固定这三项后，对所有充分大的整数 $j$，实际端点方程有一组解。解的两个参数在同一个固定邻域内唯一。反射延拓一个支撑周期后的转角精确等于 $\sigma n\pi$。

这里 $j$ 计一个支撑周期内的振荡次数，$\sigma=\pm1$。我们用坐标反射统一把起点曲率取正，原来正向曲线的曲率符号由 $\sigma$ 记录。高、低应力标记分别用 $a=t_*$ 和 $a=1/t_*$ 表示。`u` 和 `H` 分别趋于 $a$ 和 $n\pi(1+a^2)/(4\omega)$，`H` 是这里的时间参数。

## 一组方程怎样覆盖四种标记

1. [极限轨道](../../SolitonClassification/Mirror/AxisEndpoint.lean)每过四分之一周交换轴端。[第一道方程](../../SolitonClassification/Mirror/SeveralQuarters.lean)通过横截性唯一确定附近的时间参数。
2. [倒数变换](../../SolitonClassification/Mirror/ReciprocalMark.lean)保持轴比方程中的变量不变。它的正非圆根恰是上面的两个数。[两根均为单根](../../SolitonClassification/Mirror/SimpleMark.lean)，方向反转只改变极限漂移的符号。
3. [第二道方程](../../SolitonClassification/Mirror/DefectSelection.lean)确定剩下的初值。[端点实系数不为零](../../SolitonClassification/Mirror/RealAxis.lean)，所以[漂移为零强制精确转角](../../SolitonClassification/Mirror/TurnDetection.lean)。[局部唯一性](../../SolitonClassification/Mirror/IsolatedMarks.lean)也覆盖邻域里任意满足方程的轨道。

本组对应 [ThreeShapes 第 1 节第 4 部分](../HighStress/ThreeShapes.tex)的端点求解。四组带标记初值在忘掉标记后可能表示同一条曲线。仅凭这个结果还不能计数几何形状。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Mirror.MirrorAxesAudit`。本组 16 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1257 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Mirror/MirrorAxesAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Mirror` 中 126 个声明，其中 90 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
