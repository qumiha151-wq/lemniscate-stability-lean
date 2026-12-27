# 从材料参数构造弯曲坐标

[原稿第 2 节](../LongChords/MacroscopicPhase.md) · [应力恢复](../WeightedStress/README.zh.md) · [Lean 证明](../../LengthGrowth/LongChords/BendingTransport.lean)

设材料参数为 $x$，周期为 $P$。记 $b>0$ 为材料参数下的正则化弯曲密度，$h$ 为带修正项的耗散密度，$F$ 为通量。这里的 $b,F$ 只在本页表示密度和通量。假设
$$
 B(t,x)=\int_0^x b(t,v)\,dv,\qquad H(t,x)=\int_0^x h(t,v)\,dv,\qquad
 B_t=F(t,x)-F(t,0)-H(t,x).
$$
`Label.Path` 使用这个局部积分恒等式、周期性和联合连续性。它把密度恒等式和后续的几何代入分开。

## 平移常数的选取

[`Density`](../../LengthGrowth/LongChords/BendingLabels.lean) 定义
$$
 m=B(t,P),\quad z=B/m,\quad D=H-zH(t,P),\quad
 A=m^{-1}\int_0^P D b\,dx.
$$
令 $y=z+\eta(t)$，其中 $\eta(0)=0$ 且 $\eta'=(A+F(t,0))/m$。于是从 $y$ 回到 $x$ 的逆映射满足
$$
 x_y=m/b,\qquad x_t=(D-A-F)/b.
$$
输运项 $q=(D-A)/m$ 在新坐标上周期为一，均值为零，且 $m q_y=h x_y-H(t,P)$。这些结论分别由 `Density.zero`、`Density.flux` 和 `Path.index_rate` 给出。

## 逆映射和链式法则

[`inverse_joint` 与 `implicit`](../../LengthGrowth/LongChords/InverseMotion.lean) 先用严格单调性控制逆映射的连续性。空间增量写成两点之差与线段上导数平均值的乘积，因此可以分开处理时间差商和空间移动。

`Path.family` 将材料位置 $X$ 和材料速度 $U$ 变换为新坐标下的位置和速度，后者在对应的材料标签处等于 $U+X_x x_t$。空间导数只需联合连续，固定标签的时间导数在给定开区间上使用。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.BendingTransportAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 232 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/BendingTransportAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 2011 个声明，其中 1431 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
