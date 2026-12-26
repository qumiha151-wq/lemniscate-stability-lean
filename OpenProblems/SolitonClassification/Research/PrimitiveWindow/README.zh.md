# 最短周期判据、实转角修正和弦估计

[`primitive_window` 与 `winding_window`](../../SolitonClassification/Excess/PrimitiveWindow.lean) · [转数公式](../WindingLaw/README.zh.md) · [证明索引](../LengthExcess/README.zh.md)

对最大应力 $A^2$ 足够大的闭合解，以下两个判据分别使用相对误差和绝对误差。

| 假设 | 结论 |
| --- | --- |
| $L/A-\Lambda_*\le\eta$，其中 $\eta>0$ 充分小 | 给定闭合周期就是位置曲线的最短正周期。 |
| $L-\Lambda_* A\le\eta$，其中 $\eta>0$ 取决于精度 | 转数只能为 $-1,0,1$，旋转系数平方律和带符号的偏移公式的误差均小于指定精度。 |

最短周期判据仅用极限曲线在振荡段的直径运动。若有更短的周期，取它与其补周期中较短的一个。在归一化的弧长坐标中，某个整倍数可写成 $2x$，其中 $1/(2\omega)\le x\le 1/\omega$。这迫使 $Y(x)=Y(-x)$，与直径运动在该区间上的一致分离矛盾。这个论证也适用于转数为零的情形。

## 实值角度

[`EndData.angle_law` 和 `EndData.uniform`](../../SolitonClassification/Excess/InteriorAngle.lean) 证明[研究稿](../HighStress/LogarithmicLength.md)式（7）。从固定的径向内点沿指定方向走到振荡弧内点，真实的曲率积分满足

$$
 \Delta\theta=\sigma\pi+\alpha+o(1),\qquad
 \alpha=-\arg(k^2/2+i k_s)\in[-\pi/2,\pi/2].
$$

误差在振荡弧内部的任意紧子区间上一致趋零。证明先确定实值角度所在的开区间，再把误差化成应力方向与初始切向的两个主辐角。这样能确定转过的完整圈数。

## 弦方向

[`Vanishing.chord_direction` 和 `Vanishing.chord_integral`](../../SolitonClassification/Excess/ChordDirection.lean) 证明式（14）。令 $E_i$ 为比较弧以外回程的实际单位弦方向。弦长最终至少为 $1$，$E_i$ 与反向峰值应力的夹角趋零，且 $\int |T-E_i|^2\,ds\to0$。

`small_relative` 与 `small_excess` 分别把对所有序列的最终结论转成固定正误差的结论。它们只使用已证明的长度下界。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Excess.PrimitiveWindowAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1582 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Excess/PrimitiveWindowAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Excess` 中 1523 个声明，其中 1157 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
