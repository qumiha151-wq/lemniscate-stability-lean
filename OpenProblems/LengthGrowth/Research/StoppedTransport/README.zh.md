# 物理时间停住时的尺度选择和两次极限

[验收项 L1、L2](../../../Completion.zh.md) · [相位原稿第六节](../LongChords/MacroscopicPhase.md) · [局部化](../LongChords/PhaseCoordinates.md) · [集中损失估计](../ConcentratedLoss/README.zh.md)

在公共时钟上，物理时间的导数 $\alpha$ 可以在正测度集合上等于零。此处只用位置的空间 Lipschitz 界、质量正下界、正损失泛函和停钟时力项为零。损失仍可在空间上集中。

## 一个时间区间共用同一列尺度

取前一步的修正量 $D_\tau(h)$，乘以 $\mathbf 1_{\{\alpha=0\}}/\sqrt m$，再对任意固定的时间区间积分，记所得函数为 $G(h)$。[`stopped_control` 和 `Scales.speed`](../../LengthGrowth/LongChords/VanishingScales.lean) 处理随时间变化的测试函数、可测性和积分下求导。`Scales.choose` 给出 趋零序列 $h_n$，满足

$$
0<h_n<1/(n+1),\qquad h_n G'(h_n)\le 1/(n+1).
$$

这里仅使用趋零性，无须单调。证明在短区间中选取 $G$ 接近下确界的一点 $x$，再在 $[x/2,x]$ 上用中值定理。这样避免了对每个时间切片分别选尺度。

## 停钟部分的上界

先令 $h$ 趋零，再令 $\kappa$ 趋零。

1. [`edge_flux` 和 `fine_flux`](../../LengthGrowth/LongChords/TangentFlux.lean) 证明输运项在两次极限中的收敛。定义 $Z=X_y$，最终只保留 $-\operatorname{flux}_\nu(\chi'\sqrt{|Z|})/\sqrt m$。
2. [`packet_total` 和 `packet_limit`](../../LengthGrowth/LongChords/TangentMean.lean) 把平移过的 $Z$ 换回原位置，使左向弦在几乎每个可导点收敛。`offset_bound` 证明平均损失项内的误差至多是 $\|\chi\|_\infty\sqrt\kappa/2$。
3. [`stopped_le`、`held_limit` 和 `held_end`](../../LengthGrowth/LongChords/StoppedTransport.lean) 给出扣除修正量导数后的不等式和上界的两次极限。`held_meas`、`held_budget` 和 `held_final` 提供在时间上积分所需的可测性与统一控制。

这些结论处理 $\alpha=0$ 时的链式法则。还需与 $\alpha>0$ 的耗散估计合并，才能推出相位不等式。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.StoppedTransportAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 310 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/StoppedTransportAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 4165 个声明，其中 2980 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
