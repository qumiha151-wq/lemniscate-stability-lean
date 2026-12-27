# 集中损失的局部估计

[验收项 L1、L2](../../../Completion.zh.md) · [原稿式 (14)–(15)](../LongChords/MacroscopicPhase.md) · [局部等式原稿](../LongChords/PhaseCoordinates.md) · [弦相位公式](../ChordTransport/README.zh.md)

[`local_cost`](../../LengthGrowth/LongChords/ConcentratedLoss.lean) 处理有限弦长公式中正损失泛函 $\nu$ 作用的项。若 $X$ 两分量的 Lipschitz 常数均不超过 $C$，权重 $\chi\ge0$ 的 Lipschitz 常数为 $L$，$\|\nu\|\le B$，则对 $\kappa,h>0$，

$$
\nu(A-F)\le h\,D'(h)+\frac{LCB}{\sqrt\kappa}\,h.
$$

$A,F$ 沿用[前一步](../ChordTransport/README.zh.md)的左端点记法。$D$ 有界、非正，$hD'$ 也有独立于 $h$ 的界。上述估计不要求空间速度 $X_y$ 连续。

## 修正量从何而来

用三维向量 $(X(y+r)-X(y),\kappa r)$ 的欧氏长度的平方根记作 $S(r,y)$。若 $w\in[y,y+h]$，把这根弦在 $w$ 处分成两段。由三角不等式和平方根的次可加性，

$$
S(h,y)\le S(w-y,y)+S(y+h-w,w).
$$

令
$$
H(h,w)=\int_{w-h}^{w} S(h,y)\,dy-
  \int_0^h\!\bigl(S(r,w)+S(r,w-r)\bigr)\,dr,\quad
D(h)=\frac{\nu(\chi H(h,\cdot))}{h\sqrt h}.
$$

- [`remainder_nonpos` 和 `correction_range`](../../LengthGrowth/LongChords/CrossingChords.lean) 用分弦得到 $H\le0$ 和归一化后的统一界。
- [`bare_speed_ge`](../../LengthGrowth/LongChords/ChordScales.lean) 核对 $S$ 的尺度导数中来自正则化的非负项。
- [`remainder_limit`](../../LengthGrowth/LongChords/UniformBoxes.lean) 分开处理移动端点和积分内部的导数，证明差商对 $w$ 一致收敛，因此可以作用任意有界正损失泛函。
- [`credit_paid`、`credit_speed_bound` 和 `local_cost`](../../LengthGrowth/LongChords/ConcentratedLoss.lean) 核对归一化产生的 $3/2$ 系数，并控制把区间内权重换成 $\chi(w)$ 的代价。

这是原稿对数平均步骤所需的单个时间切片估计。时间积分、选取趋零尺度和最终的相位不等式另行核验。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ConcentratedLossAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 306 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ConcentratedLossAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 4041 个声明，其中 2882 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
