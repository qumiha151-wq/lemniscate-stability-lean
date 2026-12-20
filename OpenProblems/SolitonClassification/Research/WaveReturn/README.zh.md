# 非圆极限下的返回导数与实际支撑周期

[`no_cycle`](../../SolitonClassification/Cycles/ReturningCycle.lean) 证明，若一列有限频率轨道各由固定数目的真实方程解段闭合而成，初值和参数趋向非圆椭圆的主轴点及整次约化周期，则充分靠后的轨道在第一步就返回初值。

## 为什么返回导数满足判据

沿[椭圆轨道](../../SolitonClassification/Cycles/VariedReturns.lean)改变出发相位，极限返回映射固定这个方向。分别改变轴比和应力尺度，只要同步调整时长，也能精确返回。时间变化的端点导数沿轨道切向，故对任意方向，导数与恒等映射之差仍沿切向。再作用一次，这个差便为零。[`square_zero`](../../SolitonClassification/Cycles/SquareZero.lean) 由此给出[有限周期判据](../ReducedReturn/README.zh.md)所需的恒等式。

## 一次返回能恢复什么

[`run_equivalence`](../../SolitonClassification/Cycles/WaveReturn.lean) 对任意存在单调相位时钟的实际轮廓成立。固定正整数 $m$ 和任一起点。相隔 $m$ 个振荡整波后，三个随体坐标相同，当且仅当存在恰含 $m$ 个整波的支撑周期。

证明先恢复两点的曲率、曲率导数和支撑坐标，再由[初值唯一性](../../SolitonClassification/Cycles/SupportFromSample.lean)推出整条轨迹的周期性。这个周期可以是最短周期的整数倍。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Cycles.WaveReturnAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1387 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Cycles/WaveReturnAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Cycles` 中 122 个声明，其中 88 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
