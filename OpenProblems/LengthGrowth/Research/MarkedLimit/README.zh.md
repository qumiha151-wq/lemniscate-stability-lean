# 带标记测度的轨道平均

[验收项 L2](../../../Completion.zh.md) · [原稿第五节](../LongChords/PhaseCoordinates.md) · [标记的定义](../LongChords/MacroscopicPhase.md) · [Lean 结论](../../LengthGrowth/LongChords/MarkedLimit.lean)

`Marks.weak` 对每个连续 $G(s,y,u,p,T)$ 和可测钟时集合 $A$ 证明

$$
 \int_{s\in A} G\,d\Lambda_j\ \longrightarrow\
 \int_A \alpha(s)\int_0^1 g_*(s,y)
    \left(\frac1{P_0}\int_0^{P_0}G(s,y,\mathrm{tag}(s,y,\theta))\,d\theta\right)dy\,ds.
$$

$P_0$ 是无外力振子的周期。`sample` 按原流读取标记，`law` 按一个完整周期取平均，`atClock` 代入极限应力和质量。钟时与空间上的 `clockVol` 都是单位区间勒贝格测度。

- [`Marks.variable_centered`](../../LengthGrowth/LongChords/PhaseAverages.lean) 将固定测试减去周期均值，得到有周期原函数的函数。用空间上有限个连续权重逼近变系数测试，误差由总长度界控制。
- [`Marks.plug_limit` 与 `matches_frame`](../../LengthGrowth/LongChords/MarkedSlices.lean) 同时代入应力模长的平方根和方向的两个分量，并逐点还原曲率、动量、切向量。
- `Marks.averaged` 先在耗散有界的切片上求极限。`Marks.weak` 利用标记的紧性与钟速权重得到时间积分的极限。

这里只在测度上积分连续函数。含原流力的平方误差还需要核对最优法向系数与这个轨道平均的关系。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.MarkedLimitAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 360 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/MarkedLimitAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 5229 个声明，其中 3769 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
