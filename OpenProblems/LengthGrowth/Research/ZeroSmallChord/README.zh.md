# 穿越权重与短弦极限

[原稿第 4 节](../LongChords/PhaseThroughZeros.md) · [可测性](../../LengthGrowth/LongChords/ZeroCrossing.lean) · [损失下界](../../LengthGrowth/LongChords/ZeroRetention.lean) · [短弦极限](../../LengthGrowth/LongChords/ZeroSmallChord.lean)

`Cap.weight_pass` 将正应力邻域内移动基点上的局部收敛，与平移、反射后的几乎处处收敛结合。`Cap.paid_lower` 直接对非负的穿越权重使用平方损失下界。这个步骤容许应力为零处出现位置跳跃，也无需给跳跃指定集中损失的权重。

`Cap.weight_small` 在两个位置分量的共同可微点把两段代价和跨弦代价都换算到单位区间。利用分段代价的积分恒等式，得到保留系数 $2\Phi-(\Phi+D\Phi\cdot v)=\Phi-D\Phi\cdot v$，其中 $v=Z/m$。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroSmallChordAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 422 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroSmallChordAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1593 个声明，其中 1211 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
