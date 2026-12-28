# 去掉平滑参数

[原稿第 6 节](../LongChords/PhaseThroughZeros.md) · [平面反演](../../LengthGrowth/LongChords/ZeroInversion.lean) · [速度项](../../LengthGrowth/LongChords/ZeroUnsmoothing.lean) · [损失和端点](../../LengthGrowth/LongChords/ZeroCapped.lean)

`Cap.reflected` 证明平面反演的微分是反射乘 $S^{-2}$。梯度导数估计中的衰减正好抵消了这个因子。`Cap.recoil_bound` 因此在每个正应力可微点给出与 $\delta$ 无关的上界，以假设（9）中的能量为控制量。

`Cap.clock_return`、`Cap.clock_loss` 和 `Cap.read_limit` 分别去掉速度项、损失项和端点中的平滑参数。`Cap.unsmooth` 对任意时钟区间给出截断相位与这两项之间的不等式，参数 $k_0>0$ 仍然保留。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroCappedAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 443 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroCappedAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1996 个声明，其中 1550 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
