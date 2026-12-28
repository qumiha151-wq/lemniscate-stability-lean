# 短弦与正则速度的配对

[原稿第 5 节，式（13）至（18）](../LongChords/PhaseThroughZeros.md) · [加权平方界](../../LengthGrowth/LongChords/ZeroPanel.lean) · [截断与极限](../../LengthGrowth/LongChords/ZeroTruncation.lean) · [速度配对](../../LengthGrowth/LongChords/ZeroResponse.lean)

先在 $r\le h\le 2r$ 上以 $dh/h$ 积分。`Cap.Fiber.panel_bound` 把上一步的滑动积分估计转成以 $S^{3/2}$ 加权的平方界。这个权重与正则速度中的 $S$ 配对，恰好留下假设（9）的 $\sqrt S\,|W_y|^2$。

`Cap.Tame.pass` 从几乎处处收敛推出配对积分的收敛。证明用可调系数截断，把余项压到加权平方界的任意小倍数。`Cap.Fiber.response_eq` 将方程中的两个坐标还原到原尺度积分，`Cap.Fiber.response_bound` 给出与 $r$ 无关的上界。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroResponseAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 437 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroResponseAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1883 个声明，其中 1452 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
