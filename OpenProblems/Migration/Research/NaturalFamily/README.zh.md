# 自然方向与无自交的时间尺度

[实际解的联合定理](../../Migration/Carrier/Orientation/NaturalFamily.lean) · [物理时间换算](../../Migration/Carrier/Orientation/NaturalPassage.lean) · [能量公式](../EnergySequence/README.zh.md)

[`natural_family`](../../Migration/Carrier/Orientation/NaturalFamily.lean) 先固定一个正时间 $S$。对每个间隔比 $B$，存在一组光滑自由迁移解 $F_N$ 和正常数 $L,K,D$。记 $L_N,E_N$ 为初始长度和弯曲能量，$T_N$ 为观察时刻。对充分大的 $N$，同一条解满足以下结论。

* 在 $[0,r_N]$ 上保持嵌入，在整个 $[0,T_N]$ 上保持正则，转数始终是 $+1$。
* 末态最低点与初态最高点的高度差大于 $B L_N$。
* $L_N\to L$，$E_N/N^2\to K$，$T_N\to S$，并且

$$
 N^2r_N\to D,\qquad N^2(T_N-S)\to D,\qquad E_Nr_N\to KD .
$$

这里 $r_N$ 是保证无自交的时长。定理没有给出首次自交时刻，也没有要求末态自交。

## 为什么是正一

[`material`](../../Migration/Carrier/Orientation/PhaseOrientation.lean) 从上下两层的高度差推出最左端的切向量朝下。由最左端发出的弦全部指向闭右半平面，弦的方向角从起点到终点增加 $\pi$。弦的反向关系使切线的总转角恰为 $2\pi$。

[`inherit_turns`](../../Migration/Carrier/Orientation/PhaseOrientation.lean) 处理叠加微观波后的曲线。周期波切向量的模为一，实部非负。用慢曲线的切向量除去局部方向和速度，再乘平均漂移 $b$，就得到与单位波切向量距离小于一的向量。因此切向量比值不会落在非正实轴上，其连续主辐角一周后回到原值。此处没有做反向重参数化。

## 时间怎样计算

[`reference`](../../Migration/Carrier/Orientation/NaturalFamily.lean) 保留了同一个宏观解及所选的负时间 $\alpha$。[`time_identity`](../../Migration/Carrier/Orientation/NaturalPassage.lean) 将起始时刻换算成 $-D/N^2$，其中

$$
 D=\frac{-\alpha}{3\,\mathrm{stress}\,b^3},\qquad
 r_N=\frac{D-1/(N+1)}{N^2}.
$$

[`long_passage`](../../Migration/Carrier/Orientation/NaturalPassage.lean) 对同一条实际轨道调用完整相位区间上的弦长下界。切换后的过渡段耗时 $\tau/(Nb)^4$，随后是固定时长 $S$ 的普通演化。[`measured`](../../Migration/Carrier/Orientation/EmbeddedInterval.lean) 追踪等速换参和特征线换参，把时间截短造成的误差控制到 $o(N^{-2})$，并同时保留两个能量与长度极限。

## 接续证明

[最低高度的精确首项](../ExactMinimum/README.zh.md)用一段未受脉冲影响的弧得到匹配的上界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Orientation.NaturalFamilyAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1624 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Orientation/NaturalFamilyAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Orientation` 中 66 个声明，其中 57 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
