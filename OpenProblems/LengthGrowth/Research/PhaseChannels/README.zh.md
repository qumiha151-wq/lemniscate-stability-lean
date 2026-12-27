# 对全部平方可积空间测试取同一组时刻

[验收项 L2](../../../Completion.zh.md) · [原稿第四节](../LongChords/PhaseCoordinates.md) · [相位原函数](../PhaseVelocityBounds/README.zh.md)

换相位坐标时，空间测试函数会依赖当前切片，单独对每个固定测试排除零测集并不足够。本步先选取一个公共的满测集。

- [`dense_period`](../../LengthGrowth/LongChords/PeriodicDensity.lean) 给出任意正周期上的可数稠密测试族。在单位区间上，由连续函数 $f$ 减去 $x^{n+1}(f(1)-f(0))$，两端的取值就相同，平方积分误差趋零。再作光滑周期逼近并缩放周期。
- [`rms_dual` 与 `read_dense`](../../LengthGrowth/LongChords/SquareTests.lean) 用这组测试估计位移的平方范数，并用时间差商和速度泛函的界把导数等式延拓到全部平方可积测试。
- [`flow_bound` 与 `SegmentLaw.deriv`](../../LengthGrowth/LongChords/WeakChannels.lean) 控制输运项和附加速度的配对。用有理数端点构成的可数开区间覆盖物理时间内部的时钟原像。
- [`Channel.lip`、`Channel.read`、`position_channel`、`potential_channel`](../../LengthGrowth/LongChords/PhaseChannels.lean) 同时适用于位置的两个分量和相位原函数。三者在时钟下满足空间 $L^2$ 范数的 Lipschitz 估计，在几乎每个内部时刻可对所有 $L^2$ 空间测试取时间导数。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PhaseChannelsAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 336 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PhaseChannelsAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 4625 个声明，其中 3352 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
