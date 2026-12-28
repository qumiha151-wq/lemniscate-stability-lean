# 有界耗散切片上的实际相位极限

[原稿第 1 节](../LongChords/PhaseThroughZeros.md) · [Lean 证明](../../LengthGrowth/LongChords/ZeroPhase.lean)

`Visit.phase` 证明在任意一列收敛的时钟时刻上，只要这些切片的未加权耗散有统一上界，就有

$$
 b\int\sqrt{S_j}\,d\sigma \ \longrightarrow\
 \int_0^1\sqrt{m|Z|}\,dy .
$$

实际曲线的原参数公式见 `original_formula`，换元见 `Cohort.physical`。右端在所选周期 BV 代表上使用空间导数，`Regular.phase` 给出正则切片上的等价表达 $m\int S^{-1/2}\,dy$。`Limit.phase_ae` 说明物理时间前进时这条等式几乎处处成立。

取 $R=\sqrt S$。由[加权平均](../ZeroModes/README.zh.md)，先用连续权重 $1/(R^5+d^5)$ 测试。`trim_error` 把实际相位的截断误差控制为 $bd$ 乘以长度上界。极限处的可积控制函数由 `Visit.inverse_square` 和 `Visit.inv_amp` 给出，再令 $d$ 下降到零。此处没有使用加权耗散假设 (2)。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroPhaseAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 380 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroPhaseAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 667 个声明，其中 485 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
