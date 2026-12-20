# 排除无界的相位偏移

[局部交点证明](../EachReturn/README.zh.md)需要把每个可能的自交限制在目标返回附近。本节给出这个定位步骤。记 $P$ 为振子周期，$T_0$ 为极限椭圆绕行一周的慢时间。

[`bounded_offsets`](../../SolitonClassification/Counting/FiniteOffsets.lean) 考察一列相交点。第一参数在闭半波内收敛。第二参数以第 $k$ 次预期返回为基准，余下慢时间有极限 $R$，满足 $|R|\le T_0/2$。在已校准的两支上，实际相位偏移最终有界。界可以依赖这列取样。

## 为什么偏移不能逃向无穷

1. [`at_phase`](../../SolitonClassification/Counting/ContinuousPhase.lean) 将整数波取样推广至任意实相位，波内余项用紧区间控制。[`same_bearing`](../../SolitonClassification/Counting/EllipseBearing.lean) 从极限位置恢复应力方向。应力角在半周内严格单调且只变化 $\pi$，因此[余下慢时间必为零](../../SolitonClassification/Counting/NearestTurn.lean)。
2. 在慢时间趋于零的相位区间上，[`Station.speed_error`](../../SolitonClassification/Counting/AxialDerivative.lean) 允许端点相位 $x$ 无界。纵向导数与 $B M^2$ 之差趋于零，$B=\sqrt{2/w}>0$。
3. 一次中值定理给出[实际纵向位移](../../SolitonClassification/Counting/AxialGrowth.lean)

$$F_n(x_n)=b_n x_n+B E(x_n),\qquad b_n\to B\gamma>0,$$

其中 $E$ 为周期有界函数。[交点方程](../../SolitonClassification/Counting/OffsetBound.lean) 令左边有有限极限，故 $x_n$ 有界。

这个论证避免了逐波累积误差。后续全局计数还要划分各圈参数区间并处理端点。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Counting.LongOffsetsAudit`。本组 17 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1587 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Counting/LongOffsetsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Sheets.Counting` 中 88 个声明，其中 74 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
