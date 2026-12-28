# 应力的紧性与局部校正

[原稿第 1、2 节](../LongChords/PhaseThroughZeros.md) · [应力估计](../../LengthGrowth/LongChords/ZeroStress.lean) · [局部校正](../../LengthGrowth/LongChords/ZeroCorrection.lean)

`Axis.virial` 用 $\epsilon(up)'$ 控制弧段上 $gS^2$ 的积分。证明应力紧性时，可以省去对快振荡整周期的计数。对每个应力分量 $w$，先估计 $w|w|$ 的增量。利用 $|a-b|^2\le 2\left|a\,|a|-b\,|b|\right|$ 和柯西不等式，`Axis.modulus` 给出

$$
 |w(y)-w(x)|^4\le 32(D+1)(3K^2+KD)(y-x+\epsilon),\qquad 0\le y-x\le 1 .
$$

这里 $D$ 控制切片耗散，$K$ 是 `Axis` 的数据上界。`stress_selection` 给出整条覆盖直线上周期应力的一致收敛子列。

`Axis.exact_tangent` 只在当前点的应力非零时使用逆量。`Axis.local_increment` 在正应力弧上以固定斜率比较位置增量，误差由逆应力与斜率的局部偏差乘弧段参数长度，再加一个与 $\epsilon$ 成正比的项控制。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroCorrectionAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 374 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroCorrectionAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 439 个声明，其中 307 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
