# 直径型极限的长度差与能量上界

[所有闭合周期的统一上界](../Ellipse/README.zh.md)已经去掉了下文的短周期限制。这里保留直径型分支的定量估计和证明。

[实际曲线的定理](../../SolitonClassification/Limits/CubicLaw.lean) · [长度差不等式](../../SolitonClassification/Limits/ReturnArc.lean) · [能量与相位](../../SolitonClassification/Limits/MassExcess.lean) · [核验记录](verification.json)

设 $A^2$ 是最大应力，$L$ 为原曲线的闭合长度，$E=\tfrac12\int k^2\,ds$。沿用[高应力极限](../Limits/README.zh.md)的常数，记

$$
l_0=2(1/\omega+D),\qquad E_0=4D/3,\qquad
b(l)=\frac{l-l_0}{(1-\gamma)(2/\omega)}.
$$

取任何固定的 $K<4/\omega$ 和 $\varepsilon>0$。当最大应力充分大时，**每条**满足 $L/A\le K$ 的闭合曲线都满足

$$
 E_0-\varepsilon < \frac{E}{A^3} <
 E_0\bigl(1+b(L/A)^3\bigr)+\varepsilon .
$$

这里的曲线满足[相同的自相似方程和归一化](../../SolitonClassification/Limits/HighProfile.lean)。结论给出应力阈值的存在性。它未给出阈值的数值，也不要求每条有限应力的曲线已经满足 $L/A\ge l_0$。

## 为什么是三次方

考虑直径型极限，极限长度为 $l$。标记经过最大应力点的主穿越，其余穿越的归一化半径为 $r_j$。记 $\mathcal C$ 为一个周期内位置与应力同时为零的时刻集合。

由[路径长度](../../SolitonClassification/Limits/MeasuredSpeed.lean)与[位移](../../SolitonClassification/Limits/Displacement.lean)的比较，原研究稿[公式 (5)](../HighStress/DiameterChains.md)成立

$$
l-l_0\ \ge\ \mathrm{meas}(\mathcal C)+(1-\gamma)\frac2\omega\sum_j r_j .
$$

回程必须补足主穿越的位移 $2D$。在 $\mathcal C$ 上几乎处处速度为零，每次额外穿越的速率只有 $\gamma$，所以两项都要计入时长。特别地 $\sum_j r_j\le b(l)$。

[能量求和公式](../Duration/README.zh.md)给出主穿越的能量是 $E_0$，其余各贡献 $E_0 r_j^3$。由[非负级数的幂次估计](../../SolitonClassification/Limits/ReturnMoments.lean)，

$$
\sum_j r_j^3\le\Big(\sum_j r_j\Big)^3\le b(l)^3.
$$

同理，相位积分相对主穿越的增量至多为 $\pi b(l)^2/(2\omega)$。最后，椭圆型闭周期的长度至少是 $4/\omega$，所以在上述短周期范围内，任意反例序列都有直径型极限子列，导出矛盾。

## 复核

在 [SolitonClassification](../../) 下运行 `lake build SolitonClassification.Limits.DeficitAudit`。本轮 7 个新模块经 Lean 4.33.1 编译且无警告。依赖图共 302 个模块，已有依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/DeficitAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 813 个声明，其中 637 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
