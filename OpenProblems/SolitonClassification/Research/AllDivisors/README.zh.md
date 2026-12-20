# 每个公因子都给出精确的支撑周期

固定绝对绕数 $N>0$ 和最小相对应力下界 $\delta>0$。[`all_divisors`](../../SolitonClassification/Cycles/AllDivisors.lean) 给出统一的高应力门槛。对于超过门槛的非短周期轮廓，设拐点数为 $2M$。若 $d$ 同时整除 $2N$ 和 $M$，就有恰含 $M/d$ 个整波的支撑周期。结论不要求镜面对称，也不要求给定几何周期为最短。Lean 定理对每个单调相位时钟成立，其存在性由 `high_chart` 保证。

* [实际方程](../../SolitonClassification/Cycles/MotionInChart.lean) 保留旋转项。[整波采样](../../SolitonClassification/Cycles/SampleChain.lean)把整圈切成 $d$ 段，各段具有相同的相位起点和控制参数。
* [选择第一个采样点](../../SolitonClassification/Cycles/NearbyCrest.lean)时只平移不到一个整波，归一化弧长误差趋于零。[极限初值](../../SolitonClassification/Cycles/FirstVertex.lean)在非圆椭圆的主轴上。
* [分段时长](../../SolitonClassification/Cycles/DividedClock.lean)趋于约化系统的 $2N/d$ 个周期。[返回导数判据](../WaveReturn/README.zh.md)使第一个采样点一步之后精确返回。
* [`divisor_limit`](../../SolitonClassification/Cycles/DivisorReturn.lean)处理收敛序列。紧性反证和 $2N$ 的因子有限性把门槛统一。

这里恢复的是一个支撑周期。要确定最短周期，还须反过来控制任何支撑重复的次数。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Cycles.AllDivisorsAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1397 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Cycles/AllDivisorsAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Cycles` 中 171 个声明，其中 129 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
