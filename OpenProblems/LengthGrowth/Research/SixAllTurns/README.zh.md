# 任意整数转数，每时刻恰有六个简单拐点

[`Motion.six_all_turns`](../../LengthGrowth/TwoEnds/SixAllTurns.lean) 同时给出任意整数转数、时空光滑的纯法向自由弹性流、每时刻六个简单拐点和共同的长度增长率

$$
 L(t)\sim c\,t^{1/4}\log t,\qquad c>0 .
$$

计数在**任意**长度为 $4$ 的半开参数区间上成立。每个零点的曲率对参数的导数都非零。[坐标恒等式](../../LengthGrowth/TwoEnds/MaterialDeterminant.lean)还证明用来计数的曲率就是

$$
 \frac{X_uY_{uu}-Y_uX_{uu}}{(X_u^2+Y_u^2)^{3/2}} .
$$

## 先在真实弧长中数三个

[统一选取足够大的初始长度](../../LengthGrowth/TwoEnds/UniformThreshold.lean)。在归一化时间 $\tau$，用 $s$ 表示从两臂接点量起的真实有符号弧长。各臂的[移动坐标](../../LengthGrowth/TwoEnds/ArmAccuracy.lean)在内段等于恒等映射，在外段保持单调。外段上可分别使用原位置和移动后位置的尾部衰减。由此得到[单臂估计](../../LengthGrowth/TwoEnds/PanelAccuracy.lean)和[双臂估计](../../LengthGrowth/TwoEnds/SignedAccuracy.lean)。

[还原弧长](../../LengthGrowth/TwoEnds/ActualCoordinate.lean)后，[误差界](../../LengthGrowth/TwoEnds/ActualError.lean)为

$$
 |k-U|\le e^{-\eta\tau}/100,\qquad
 |k_s-U'|\le e^{-\eta\tau}/500\quad (|s|\le48).
$$

第一条在全弧成立。由[三零点判据](../../LengthGrowth/Inflections/RobustThree.lean)，非反射弧上恰有三个零点，均满足 $|s|<48$ 和 $|k_s|>9/800$。这允许中间的零点移动。

## 反射与换参

[反射函数相等](../../LengthGrowth/TwoEnds/FoldedObservation.lean)把实际演化接到[零点计数](../../LengthGrowth/TwoEnds/MovingZeros.lean)。三个零点位于开弧内部，与反射出的三个零点互异。正的缩放因子和保向的圆周换参都保持零点个数与单性。最后[同一条轨道](../../LengthGrowth/TwoEnds/SixEvolution.lean)同时满足计数和[光滑增长定理](../MaterialGrowth/README.zh.md)的条件。

## 接续证明

[弯曲能量和最大曲率](../AllTurnEnergy/README.zh.md)给出同一条轨道的能量修正项与峰值极限。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.SixAllTurnsAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1180 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/SixAllTurnsAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 4082 个声明，其中 2852 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
