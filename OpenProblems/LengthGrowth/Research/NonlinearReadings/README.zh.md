# 演化解族的精确初始闭合

[`Motion.actual_closure`](../../LengthGrowth/TwoEnds/ClosedInputs.lean) 给出式 (7) 第三个方程的非线性解。设 $R$ 足够大，$|n\pi|\le R$，记 $r=e^{-R/1024}$。在[线性右逆](../LinearSystem/README.zh.md)给出的解族中，固定范数分别不超过 $r/2$ 的两侧曲率受迫项和速度输入，存在唯一满足 $|z|\le r$ 的初始读数 $z$，使总转角与端点投影都满足原始闭合条件。

唯一性限于该解族中的小读数。它不意味着几何流或所有初始形状唯一。

## 标量约束

把输入记为 $x=((g,z),b)$。令 $D x$ 是线性解在零时刻的两侧曲率扰动。线性右逆已保证 $\beta D x=z$。设 $E$ 为两项闭合量的二次余项，则

$$
H(x)=-\mathcal C(K_0)-E(Dx).
$$

[`feedback_iff`](../../LengthGrowth/TwoEnds/ClosureData.lean) 证明 $H(x)=z$ 等价于原来的两项几何条件。[`Fixed.closure`](../../LengthGrowth/TwoEnds/ClosedRepresentatives.lean) 允许两侧分别换成几乎处处相等的代表。

## 压缩估计

[初始迹的范数界与余项估计](../../LengthGrowth/TwoEnds/ClosureLipschitz.lean)给出

$$
|H(0)|\le 2e^{-R/256},\qquad
|H(x)-H(y)|\le 8C^2 R^2(\|x\|+\|y\|)\|x-y\|.
$$

在半径 $r$ 的球上，充分大的 $R$ 使第一项小于 $r/2$，第二式的 Lipschitz 常数小于等于 $1/2$。两个给定输入可以是常量。[`LinearSolve.solve`](../../LengthGrowth/TwoEnds/ClosureLoop.lean) 也允许它们依赖 $x$，前提是各自满足相同的零点界和压缩界。将这一版本应用到完整演化，还需验证式 (7) 前两行的右端。

## 接续证明

[两端独立误差](../StaticInputs/README.zh.md)代入曲率与速度的实际输入，给出解的指数界。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.NonlinearReadingsAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 985 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/NonlinearReadingsAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 2253 个声明，其中 1574 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
