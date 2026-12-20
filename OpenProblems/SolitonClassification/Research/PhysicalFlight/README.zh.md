# 从实测曲线得到射击方程的精确解

[`physical_flight`](../../SolitonClassification/Mirror/PhysicalFlight.lean) 证明，对每个相对应力下界 $\delta>0$，都有统一的门槛 $B$。若闭曲线的峰值应力至少为 $B$，最小相对应力至少为 $\delta$，有 $2M$ 个拐点，总转角为 $\sigma N\,2\pi$，那么从任一正曲率镜面点出发都能得到 `Closes` 的根。这里 $\sigma=\pm1$，射击使用 $2N$ 个四分之一转和 $M$ 个半波。

1. 在[半个几何周期](../GeometricHalf/README.zh.md)内按振荡相位重新计时，以起点应力归一化。两个射击参数是带符号的法向支撑比和半波总尺度除以起点应力。
2. [四个微分方程](../../SolitonClassification/Mirror/TraceEquations.lean)来自实际运动。第五个量由[沿轨迹积分](../../SolitonClassification/Mirror/AugmentTrace.lean)恢复。[时钟恒等式](../../SolitonClassification/Mirror/TraceClock.lean)给出有限频率的精确系数。
3. [统一相位估计](../../SolitonClassification/Mirror/SafePhase.lean)保证所有相位的分母为正。[`Origin.closes`](../../SolitonClassification/Mirror/PhysicalHits.lean)同时核验初值、定义域、导数和两个实端点条件。

这一方向允许把射击法的局部唯一性用于任意给定的镜面对称解。还需要证明参数确实进入相应的唯一性邻域。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Mirror.PhysicalFlightAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1345 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Mirror/PhysicalFlightAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Mirror` 中 736 个声明，其中 559 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
