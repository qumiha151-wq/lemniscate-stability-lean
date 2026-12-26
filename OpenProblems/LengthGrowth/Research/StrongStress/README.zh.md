# 归一化应力变量在内部紧区间上的强收敛

[原稿第 3 节](../LongChords/LengthRecovery.md) · [移动半径估计](../MovingChords/README.zh.md) · [主定理](../../LengthGrowth/LongChords/StrongStress.lean)

`Evolution.Sequence.Limit.uniform_gap` 对 $V_j=m_jW_j/|W_j|^2$ 的每个实坐标证明
$$
 \sup_{t\in K}\int_0^1|V_j(t,y)-X_y(t,y)|^2\,dy\to0
$$
其中 $K$ 是物理时间内部的紧集。`Limit` 使用上一节的有限频率估计和能量一致收敛。`Profile` 包含位置的收敛、空间导数与端点差的一致性、导数平方积分的时间连续性，以及几乎处处可用于比较的正则切片。这些是从极限坐标回到弯曲能坐标时需要核验的数据。

## 在固定时刻比较

令 $t_j\to s$。[`Limit.upper`](../../LengthGrowth/LongChords/LaterSlice.lean) 首先选取足够大的初始半径系数 $L$，再在 $s$ 右边固定足够近的正则时刻 $t$。到达该时刻时，移动半径趋于 $\sqrt{t-s}>0$。位置的一致收敛和区间平均不增加平方范数，给出所需的上界。这一步无需在 $t_j$ 处控制未缩放的瞬时耗散。

## 通过区间积分识别强极限

`primitive_error` 证明每个子区间上的积分误差趋于零。若某个平方可积函数正交于所有这些区间的示性函数，它的原函数处处为零，故函数本身几乎处处为零。`IntervalTests.dense` 据此证明测试空间稠密。`IntervalTests.strong` 用平方范数的单侧上界和稠密测试推出强收敛。最后 `compact_uniform` 允许时刻随频率变化，给出紧集上的一致结论。

这里的变量是 $V_j$。恢复 $W_j$ 还须在远离原点的圆环上反演。恢复原曲线的长度还要用振荡器的平均公式。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.StrongStressAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 185 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/StrongStressAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 713 个声明，其中 497 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
