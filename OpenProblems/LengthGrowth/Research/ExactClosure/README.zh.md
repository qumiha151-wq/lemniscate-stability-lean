# 任意转数的精确初始闭合

[`all_initial_turns`](../../LengthGrowth/TwoEnds/InitialMatching.lean) 证明存在同一个旋转剖面 $U$ 和常数 $D>0$，使得对每个整数 $n$ 及充分大的 $R$，取

$$
M=R-n\pi/2,\qquad L=R+n\pi/2 .
$$

设 $K$ 是两端分别截断后的剖面。存在光滑函数 $u$，支集包含于 $[L/2,3L/4]$，使得

$$
\max_{0\le j\le 4}\sup_x |u^{(j)}(x)|\le D e^{-R/256}/L.
$$

曲率 $K+u$ 满足两个[精确闭合条件](../CommonAxis/README.zh.md)，任取初始位置和切角都有共同反射轴。反射后的周期曲率恰有六个简单零点。更强的 `initial_matching` 允许同时选取满足窗口条件的所有 $M,L,n$。

## 先指定弯角，再解一个标量方程

1. 在右侧圆弧段上，位置投影变分的权重恰为 $C-\cos(L-x)$。复用[两个校准函数](../../LengthGrowth/ActualFlow/CorrectorPair.lean)，它们对弯角与投影的响应分别为 $(1,C)$ 和 $(0,1)$。若要输出 $z=(z_1,z_2)$，取系数 $z_1$ 和 $z_2-Cz_1$ 即可。[精确列公式](../../LengthGrowth/TwoEnds/LocalColumns.lean)无需计算近似行列式。
2. [光滑性与导数估计](../../LengthGrowth/TwoEnds/ControlJets.lean)和[线性右逆](../../LengthGrowth/TwoEnds/RightInverse.lean)给出一致界 $A\|z\|/L$。
3. 弯角完全线性。投影仍有二次余项。保持 $z_1$ 不变，只把 $z_2$ 换成 $z_2+s$，用[标量求根](../../LengthGrowth/TwoEnds/SolveReadings.lean)精确消去余项。系数向量的范数至多增至原来的两倍。
4. [右端修正](../../LengthGrowth/TwoEnds/ExactRepair.lean)在整个左半段为零。[统一指数估计](../../LengthGrowth/TwoEnds/UniformRepair.lean)保证可直接应用[反射计数定理](../DoubleCount/README.zh.md)。

这给出了[一般转数文稿](../RotatingFront/AllTurning.md)所需的初始几何条件。沿整个时间区间求解带有初值限制的双端演化仍需额外证明。

## 接续证明

[任意转数的光滑闭曲线](../InitialLoops/README.zh.md)把初值积分为平面坐标，并由坐标导数复核几何曲率与实际长度。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.ExactClosureAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 789 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/ExactClosureAudit.lean)覆盖本次导入的 `LengthGrowth` 中 8542 个声明，其中 6399 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
