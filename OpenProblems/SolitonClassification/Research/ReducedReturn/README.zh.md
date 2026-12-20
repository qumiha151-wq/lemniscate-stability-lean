# 用三个实变量研究返回周期

[研究稿第一节](../HighStress/ThreeShapes.tex)还讨论没有假设镜面对称时的周期。这里保留两个随体坐标和应力大小，把膨胀与旋转系数带来的两项扰动都写进[约化方程](../../SolitonClassification/Cycles/ReducedField.lean)。

## 一条局部判据

设一串闭合采样轨道的步数固定为正整数 $d$，参数和第一个点分别收敛到极限参数和极限不动点。端点映射关于参数与初值光滑，值取在包含所有频率及其极限的连续函数空间中。若极限端点映射对初值的导数 $A$ 满足 $(A-I)^2=0$，则充分靠后的轨道都有相邻两点完全相同。

[`collapse`](../../SolitonClassification/Cycles/CycleCollapse.lean) 只需第一个点收敛，其余有限个点的收敛由[端点递推](../../SolitonClassification/Cycles/EndpointCycles.lean)推出。证明在极限点用一次严格可微的余项估计，再用[闭合多边形估计](../../SolitonClassification/ShearReturn.lean)。

## 如何用于曲线

[`maps`](../../SolitonClassification/Cycles/ReducedReturn.lean) 构造了约化方程所需的端点映射。[`mean_path`](../../SolitonClassification/Cycles/EllipseMotion.lean) 给出允许平移相位和改变尺度的平均方程精确解。应用判据仍须验证导数条件，以及实际曲线产生的采样轨道满足这些条件。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Cycles.ReducedReturnAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1378 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Cycles/ReducedReturnAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Cycles` 中 76 个声明，其中 50 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
