# 正应力下的极限相位

[收尾清单 L1](../../../Completion.zh.md) · [原稿](../LongChords/MacroscopicPhase.md) · [相位坐标式 (7)](../LongChords/PhaseCoordinates.md) · [主定理](../../LengthGrowth/LongChords/MacroscopicPhase.lean)

## 从原曲线列到相位不增

`LengthGrowth.LongChords.Recovery.Material.Balance.macroscopic_phase` 从一列自由弹性流出发，选出同一条严格递增的子列。该子列上的曲线、时钟、弯曲能量、绕数极限和局部损失分别由 `Profile` 与 `Distribution` 记录。相位
$$
 \mathcal P(s)=\int_0^1\sqrt{m(s)|X_y(s,y)|}\,dy
$$
在新时钟上不增。在物理时间严格介于两端时，它等于绕数确定的常数 $P$。局部耗散及位置方程仍使用同一份极限数据。

- `Flow` 提供原流、公共正时长、归一化长度与应力上界。`Annular` 提供两个下界，下界可取原下界与 $1$ 的较小者。`SmoothStart` 把原稿的闭时间段光滑解释为初端有局部光滑延拓。初端通量涉及五阶导数。基础类型 `ForwardImmersion` 单独只要求初端到四阶连续。延拓在负时间无需满足流方程。
- `bounded_slices` 允许每条曲线取不同的时刻，只要求这些时刻在新时钟下收敛且耗散有公共上界。它同时给出几何相位 $b\int\sqrt S\,d\sigma$ 的极限及 $\mathcal P=m\int S^{-1/2}\,dy$。`Profile.paired` 给出同一条件下的应力恢复。
- [`dissipation`](../../LengthGrowth/LongChords/SharpDissipation.lean) 与 [`motion`](../../LengthGrowth/LongChords/ClockMotion.lean) 可直接应用于主定理返回的 `Profile` 和 `Distribution`。两者分别给出式 (10) 与式 (11) 的空间测试形式。

## 如何合并两类时刻

1. [`Scales.estimate`](../../LengthGrowth/LongChords/TimeDomination.lean) 在任意固定子区间上选择共用的一列弦长。由有界修正量的尺度导数控制停钟时的集中损失，积分误差趋零。此处使用中值定理，替代原稿的对数平均步骤。
2. [`Route.estimate`](../../LengthGrowth/LongChords/PhaseMajorant.lean) 把实际速度的两个分量与质量导数放在同一个满测集上。正速度时用链式法则，停钟时用带修正项的估计。
3. [`Route.integrated`](../../LengthGrowth/LongChords/PhaseMonotonicity.lean) 对固定的非负周期 $C^1$ 权函数，依次通过弦长和正则化极限。两次积分均有支配界。
4. [`drift_sign`、`antitone` 与 `interior_phase`](../../LengthGrowth/LongChords/MacroscopicPhase.lean) 用[耗散差额](../PhaseDeficit/README.zh.md)证明相位不增，再用物理时间两侧的正速度切片确定内部相位。

结论只涉及所取极限。未主张原曲线的逐时相位不增，也未去掉应力下界。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.MacroscopicPhaseAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 326 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/MacroscopicPhaseAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 4486 个声明，其中 3239 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
