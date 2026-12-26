# 两个半相位为什么对应同一位置

[分类索引](../NearMinimum/README.zh.md) · [物理匹配](../PhaseMeeting/README.zh.md) · [符号比较](../OscillatorPulse/README.zh.md)

[`Placed.lift`](../../SolitonClassification/NearMinimum/ArclengthPhase.lean) 把实际曲线的慢时间相位拉回截面后的内层弧长。正应力、截面上有向斜率的符号和单位生成元给出同一套振子与导数公式。弧长缩放可以任意选为正值。

[`Fast.chart`](../../SolitonClassification/NearMinimum/HalfPhaseChart.lean) 在相位速度为正的区间上构造反函数。只在该区间像的内部求导，因此不需要在截面附近先假定全程单调。

## 极限定位与精确相遇

1. 计数确定的半相位除以频率尺度后，趋向慢时间中心的累积质量。质量函数严格递增，在中心两侧各取一个固定时间即可夹住半相位。[`Approach.back`](../../SolitonClassification/NearMinimum/HalfPhaseMatch.lean) 由此证明反函数选出的慢时间趋向中心。
2. 反向的慢时间 $t$ 换成正向坐标就是 $2t_*-t$，其中 $t_*$ 为中心。因为两侧的终点都趋于 $t_*$，变换后的点最终落在另一侧的单调区间内。
3. 两个提升相位之和恰为零点计数指定的总相位。于是反向终点换到正向坐标后也恰好达到半相位。正向相位的单射性给出两个位置精确相同。
4. `Cubic.actual` 把这一等式和曲线的周期性结合，推出四条匹配条件。

这里的 `Approach` 要求两条实际波段各自有延伸到中心以后的单调区间。`Cubic.approach` 从已有截面极限和计数极限中提取所需的质量收敛。构造足够长的单调区间及其一致估计是下一步。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.HalfPhaseMatchAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1645 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/HalfPhaseMatchAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 2652 个声明，其中 1841 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
