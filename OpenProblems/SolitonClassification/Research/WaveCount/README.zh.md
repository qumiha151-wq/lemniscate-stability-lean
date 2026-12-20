# 拐点数与振荡指标的定量关系

记 $D$ 为直径构造的长度尺度，$j$ 为射击时选定的整数指标，$N_0$ 为最小周期内曲率变号零点数。[`Series.four_indices`](../../SolitonClassification/Ray/PeriodCounts.lean) 给出一个与序号无关的 $K>0$，使充分靠后的每条曲线满足

$$|N_0-4j|\le K D^{4/3}.$$

这里 $D$ 是 Lean 的 `z.R^3`，所以右侧写作 `K * z.R^4`。[`Series.count_error`](../../SolitonClassification/Ray/PeriodCounts.lean) 还允许在变号零点之外计入任意一部分其余零点。计数窗口是以应力峰为起点的左闭右开完整周期，端点不会重复计算。

## 两个误差来源

1. [恢复物理弧长](../../SolitonClassification/Ray/PhysicalRate.lean)后，频率积分的被积函数为 $\sqrt{2|S|}$。反射将全周期化为半周期的两倍。去程积分至多为 $2D^{4/3}$。回程用[实际相位导数](../../SolitonClassification/Ray/AccumulatedClock.lean)控制误差，半周期的主项为 $2j$ 个零点。
2. [通用弧段计数定理](../../SolitonClassification/Limits/ArcEstimates.lean)控制实际零点数与积分预测之差。利用 $H=A^2=O(D^2)$ 和 $L/A$ 有界，[`count_transfer`](../../SolitonClassification/Ray/CountConversion.lean)把误差也控制到 $D^{4/3}$。

因此即使在极限应力消失的长弧上，也不需要假设相位单调或每个零点都简单。[`index_mass` 和 `counts_mass`](../../SolitonClassification/Ray/IndexAsymptotic.lean) 给出了除以 $D^2$ 后的极限积分。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.WaveCountAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 500 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/WaveCountAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 1282 个声明，其中 914 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
