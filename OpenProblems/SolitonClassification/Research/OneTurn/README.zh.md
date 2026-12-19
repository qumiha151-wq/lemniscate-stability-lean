# 非零转数的自相似解，直到二重圆能级

[英文证明](Proof.md) · [Lean 主定理](../../SolitonClassification/OneTurn/DoubleCircle.lean) · [编译与公理检查](verification.json) · [返回能级专题](../../../Topics.zh.md#能级和形状刚性)

设闭曲线的长度为 $L$，有向曲率为 $k$，能量为 $U=L\int k^2\,ds$。按弧长计入重复遍历，允许自交、平移和旋转。

**若 $U\le 16\pi^2$ 且转数非零，自相似解只有圆。** 转数为 $\pm1$ 时是一次覆盖圆，能量为 $4\pi^2$。转数为 $\pm2$ 时是二重圆，能量恰为 $16\pi^2$。转数的绝对值不能更大。

[第三能级](../Third/README.zh.md)满足 $36\pi<U_3\le16\pi^2$。如果 $U_3<16\pi^2$，达到它的每条曲线都必须是**零转数、单次遍历**的曲线。零转数在这个开区间内有没有解，仍需研究。二重圆能级上也尚未排除同能量的零转数解。

## 更强的耗散不等式

令 $F=k''+k^3/2$。同样的能量和转数条件下，只要曲率非常数，就有

$$
\left(\int k^2\,ds\right)\left(\int kF\,ds\right)
<2L\int F^2\,ds .
$$

这个不等式适用于一般闭曲线。自相似解的[平衡恒等式](../../SolitonClassification/Turning/Balance.lean)迫使两边相等，因此曲率只能是常数。

在 $36\pi\le U\le16\pi^2$ 且转数为 $\pm1$ 时，还能给出[统一耗散下界](../../SolitonClassification/OneTurn/Uniform.lean)。令

$
\mathcal D=L^4\left(2L\int F^2\,ds-\int k^2\,ds\int kF\,ds\right).
$

则 $\mathcal D>U^3/4000$。如果只知道耗散为正，仍可能出现能量下降得太慢、长期停留在这个区间的情况。统一下界正是研究一般曲线演化所需要的额外信息。

## 证明的三个关键步骤

1. **检验反向曲率。** 把总转数调成 $1$，取 $v=\max(-k,0)$。在每个反向弧段上先把 Nash 不等式写成局部积分的线性不等式，再借助原函数的最大值拼接。零点聚集时也成立。[拼接](../../SolitonClassification/OneTurn/Excursion.lean) · [积分换元](../../SolitonClassification/OneTurn/Peak.lean) · [全周期估计](../../SolitonClassification/OneTurn/LobeBounds.lean)
2. **利用闭合。** 让角度权函数对准反向转角最大的弧段。用六次多项式给出平均值下界，再证明反向转角小于整圈的 $0.416$。同一条弧段上的积分还控制了曲率从零变负再回到零的代价。[权函数](../../SolitonClassification/OneTurn/Weight.lean) · [闭合](../../SolitonClassification/OneTurn/ClosureCost.lean) · [转角上界](../../SolitonClassification/OneTurn/Mass.lean) · [过渡估计](../../SolitonClassification/OneTurn/Transition.lean)
3. **消去剩余参数。** 两种检验把曲线问题化成一个三角形上的仿射不等式。五组有理参数覆盖全部区间。最后只需用端点距离的非负性核对最高八次的多项式，不依赖采样或外部数值程序。[力的检验](../../SolitonClassification/OneTurn/Dual.lean) · [无量纲化](../../SolitonClassification/OneTurn/Units.lean) · [带权下界](../../SolitonClassification/OneTurn/Weighted.lean) · [仿射不等式](../../SolitonClassification/OneTurn/Obstruction.lean) · [顶点](../../SolitonClassification/OneTurn/Triangle.lean) · [区间核验](../../SolitonClassification/OneTurn/Cells.lean)

## 怎样复核

在 [SolitonClassification 项目](../../)中使用固定的 Lean 4.33.1 和 mathlib 版本，运行 `lake build SolitonClassification.OneTurn.TurnAudit`。主结论可直接查看 [Rigidity](../../SolitonClassification/OneTurn/Rigidity.lean) 与 [DoubleCircle](../../SolitonClassification/OneTurn/DoubleCircle.lean) 中的 `rigid`、`strict_loss`、`nonzero_turn` 和 `third_level_reduction`。

新版 17 个模块均已编译通过，无警告。总依赖图含 555 个模块。已有依赖按源文件、编译对象和直接依赖的 SHA-256 复用。[公理检查](../../SolitonClassification/OneTurn/TurnAudit.lean)覆盖新命名空间的 385 个声明，其中 290 个是定理。允许的公理只有 `propext`、`Classical.choice` 和 `Quot.sound`。
