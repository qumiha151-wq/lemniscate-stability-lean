# 回程的完整位置与应力极限

[`Run.return_limit`](../../SolitonClassification/Ray/ReturnLimit.lean) 证明了下述一致估计。记 $t=(s-R^3)/R^3$，$Y=X/R^3$，$W=S/R^6$，令 $e_\beta$ 为去程中部的单位切向量。固定初始尺度和射击范围后，随着 $R\to\infty$，

$$
Y(t)=(1-\gamma t)e_\beta+o(1),\qquad
W(t)=-\frac{2t-\gamma t^2}{3}e_\beta+o(1).
$$

误差在所有达标轨道以及整个 $0\le t\le2/\gamma$ 上一致趋零。对开区间中的任意紧子集，归一化应力方向也一致趋向 $-e_\beta$。方向结论只在应力非零处使用。

## 如何确定方向

[上一节](../OpenLimits/README.zh.md)给出局部一致收敛子列和极限的初始数据。下文的 $Y,W$ 表示一条这样的极限轨道。

1. 在首个正应力区间上，用平均方程的[伴随变量](../../SolitonClassification/Limits/RotationSystem.lean) $C$ 表示角动量 $Y\overline C-C\overline Y$。它的导数为零，且 $C(0)=0$，所以[角动量恒为零](../../SolitonClassification/Ray/AreaConstant.lean)。
2. 因此 $Y$ 与 $W$ 平行，[应力方向的导数为零](../../SolitonClassification/Ray/ParallelStress.lean)。记常方向为 $e$。[积分方程](../../SolitonClassification/Ray/StraightReturn.lean)得 $Y=Y(0)+\gamma t e$ 以及 $W=-2tY(0)/3-\gamma t^2 e/3$。
3. 由 $W=|W|e$ 和 $|Y(0)|=1$，[方向只能取 $e=-Y(0)$](../../SolitonClassification/Ray/IncomingSign.lean)。于是 $|W|=(2t-\gamma t^2)/3$，在 $0<t<2/\gamma$ 内严格为正。[首次零点论证](../../SolitonClassification/Ray/FullReturn.lean)把公式延伸到整个闭区间。
4. [同时提取射击参数与观测时刻的子列](../../SolitonClassification/Ray/RunUniformity.lean)给出一致收敛。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Ray.ReturnLimitAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 331 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Ray/ReturnLimitAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Ray` 中 837 个声明，其中 576 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
