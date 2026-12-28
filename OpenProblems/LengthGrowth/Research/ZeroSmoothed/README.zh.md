# 短弦极限与平滑不等式

[原稿第 5 节和第 6 节](../LongChords/PhaseThroughZeros.md) · [切片极限](../../LengthGrowth/LongChords/ZeroTangent.lean) · [时间与弦长的交换](../../LengthGrowth/LongChords/ZeroJoint.lean) · [平滑不等式](../../LengthGrowth/LongChords/ZeroSmoothed.lean)

`Cap.Fiber.tangent_rate` 对弦长为零处的速率延拓使用柯西中值定理。`Cap.Fiber.short_test` 把两边差商合并，得到带负号的空间梯度导数，所需的二阶展开只在应力的可微点使用。`Cap.Fiber.response_limit` 在每个满足条件的切片上得到式（14）。

`Cap.workScale_swap` 在任意时钟区间上交换两个积分。`Cap.return_L1` 在假设（9）下验证正则项的二倍尺度积分在时钟 $L^1$ 中收敛。积分使用 $dh/h$，因此极限带有 $\log 2$。`Cap.smoothed` 已将共同因子约去，给出每个 $k_0,\delta>0$ 的平滑相位不等式。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroSmoothedAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 440 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroSmoothedAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1939 个声明，其中 1496 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
