# 耗散有界的移动时刻与原应力恢复

[原稿第 3 节](../LongChords/MacroscopicPhase.md) · [位置紧致性](../PositionCompactness/README.zh.md) · [Lean 证明](../../LengthGrowth/LongChords/MovingStress.lean)

设公共时钟上的 $s_j\to s$，对应物理时刻的耗散有统一上界。`Material.stress_at_moving_times` 在两个位置分量、时钟和能量已按同一条子列收敛，并给定配对的有限频率 Frenet 数据时，证明原应力在一个闭周期上一致收敛到
$$
 W(s,y)=m(s)\frac{X_y(s,y)}{|X_y(s,y)|^2}.
$$
`Matched` 要求两个分量来自同一组曲率数据和正交标架，给出的有限频率应力取自这组标架。极限导数的存在、连续性和正下界都在推导中取得。

## 空间紧致性和唯一性

[`Frame.cost_increment`](../../LengthGrowth/LongChords/StressSlices.lean) 结合局部质量、加权平方估计和一个周期的预算，控制半径 $2h$ 内的归一化应力分量 $V_j$ 的振荡，界为 $\sqrt{2hCd}$。这里的 $d$ 表示该分量的估计预算，$2h\le1$ 且 $h\ge\epsilon_j$。因此可以抽出一致收敛的空间子列。

利用已有的 [`primitive_error`](../../LengthGrowth/LongChords/LaterSlice.lean)，每个子列极限的原函数都是 $X(s,y)-X(s,0)$。[`Samples.identify`](../../LengthGrowth/LongChords/GradientIdentification.lean) 用闭区间内的导数处理了两个端点。`Samples.convergence` 再对任意违反一致收敛的子列重复抽取，得到矛盾。`Samples.profile` 同时保留原函数和可微性结论。

## 反演

[`Clocks.masses`](../../LengthGrowth/LongChords/StressInversion.lean) 控制正则化质量与能量之间的差，至多为 $\epsilon_j^2 M$。`Axis.Aligned.dual` 由正交性得到 $|V_j|^2=m_j^2/|W_j|^2$。`Axis.Aligned.recover` 证明正下界和两分量反演，继而由紧区间上的一致收敛得到上式。整个过程只要求所选时刻序列的耗散有界。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.MovingStressAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 221 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/MovingStressAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 1698 个声明，其中 1200 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
