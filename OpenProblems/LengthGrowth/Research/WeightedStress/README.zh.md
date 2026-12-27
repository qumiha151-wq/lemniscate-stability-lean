# 一个空间周期上的加权应力恢复

[原稿公式（7）](../LongChords/MacroscopicPhase.md) · [移动时刻](../MovingStress/README.zh.md) · [时钟速度](../ActiveTimes/README.zh.md) · [Lean 证明](../../LengthGrowth/LongChords/WeightedStress.lean)

`Material.weighted_stress` 以同一子列上的时钟、位置收敛和配对 Frenet 数据为输入，并假设有限频率应力的两个分量在时空矩形上连续。它给出两个取值于 $C([0,1],\mathbb R)$ 的强可测函数。记这两个分量组成的场为 $W$，则
$$
 \int_0^1\alpha_j(s)\sup_{0\le y\le1}|W_j(s,y)-W(s,y)|^2\,ds\longrightarrow0.
$$
`gap₂_value` 核对了连续函数范数与上式中欧氏距离平方上确界的对应关系。几乎处处在 $\tau'(s)>0$ 时，对每一个空间标签都有
$$
 |X_y(s,y)|^2\ge \frac{(1/K_0)^2}{2K_0^2},\qquad
 W(s,y)=m(s)\,\frac{X_y(s,y)}{|X_y(s,y)|^2}.
$$
这里 $K_0$ 是有限频率坐标数据中的统一界，空间端点使用区间内导数。

## 从移动时刻到时间积分

1. `paired_fields` 对任意耗散有界的子列使用移动时刻恢复定理，同时由标架得到两个有限频率分量的统一界。
2. [`Spatial.observe`](../../LengthGrowth/LongChords/StressFields.lean) 利用 $\alpha_j=\Delta_j/(1+d_j)$ 把速度的正下界换成耗散上界。
3. [`Spatial.strong`](../../LengthGrowth/LongChords/StressFields.lean) 用有限频率连续场值域的可数并及其闭包验证极限场值域的可分性，再用可测选取证明强可测性。
4. `Spatial.paired` 用两个分量的平方距离之和控制欧氏误差，应用支配收敛。`Clocks.supported` 保证反演公式在物理时间前进的时刻几乎处处成立。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.WeightedStressAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 226 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/WeightedStressAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 1797 个声明，其中 1272 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
