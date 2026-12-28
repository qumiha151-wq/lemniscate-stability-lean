# 任意端点与尺度边界

[原稿第 4 至 6 节](../LongChords/PhaseThroughZeros.md) · [保留损失](../../LengthGrowth/LongChords/ZeroDebt.lean) · [端点极限](../../LengthGrowth/LongChords/ZeroEndpointLimit.lean) · [尺度抵消](../../LengthGrowth/LongChords/ZeroDyadic.lean)

`Cap.during_limit` 把穿越权重的短弦极限放进空间和时钟积分。`Cap.loss_octave` 用截断与支配收敛，在每个充分小的区间 $[r,2r]$ 上保留有限流的损失下界。`Cap.ends` 只用空间 BV 性质，因此包括例外时刻的两个端点。

`Cap.no_rise` 说明有界的尺度边界项不能在每一个充分小的相邻尺度上都有固定的正增量。先固定有限个尺度，再令序列下标充分大，就能同时使用这些尺度上的估计。`Cap.from_return` 据此把平滑相位不等式归结为式（13）的二倍尺度平均极限。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroDyadicAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 425 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroDyadicAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1622 个声明，其中 1236 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
