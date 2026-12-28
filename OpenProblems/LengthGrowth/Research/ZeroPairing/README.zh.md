# 随曲线变化的测试函数

[原稿第 2 节末](../LongChords/PhaseThroughZeros.md) · [测试函数](../../LengthGrowth/LongChords/ZeroTesting.lean) · [速度配对](../../LengthGrowth/LongChords/ZeroPairing.lean)

`Tests` 记录有限曲线上的连续测试函数、统一有界性、空间变差上界以及沿收敛时间序列的空间 L¹ 收敛。`Tests.diagonal` 用短弧估计控制对角替换的误差。`Tests.passage` 先用有限值时间函数冻结测试函数，再取极限，时间集可以是任意可测集。

`Limit.moving_tests` 将上述结论应用到两个坐标的正则速度。速度在极限中的系数仍含物理时间的导数，因此在时钟停止处为零。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroPairingAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 403 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroPairingAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1093 个声明，其中 815 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
