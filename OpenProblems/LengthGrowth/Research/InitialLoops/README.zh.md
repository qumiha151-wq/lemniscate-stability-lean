# 任意转数的光滑闭合初始曲线

[`every_class`](../../LengthGrowth/TwoEnds/EveryClass.lean) 从同一个旋转剖面出发，构造实际的平面闭曲线。对充分大的 $R$，以下结论对每个满足 $|n\pi|\le R$ 的整数 $n$ 同时成立。

- 坐标 $X,Y$ 无穷次光滑，周期为 4，参数速度恒等于 $R>0$，长度恰为 $4R$。
- 切角的实值提升满足 $\theta(x+4)=\theta(x)+2n\pi$。
- 由坐标计算的有向曲率
  $k=(X'Y''-Y'X'')/(X'^2+Y'^2)^{3/2}$
  在任意半开周期恰有六个零点，每个零点的导数都非零。

结论同时保留[初始修正](../ExactClosure/README.zh.md)的作用区间和各阶估计，因而适用于[一般转数构造](../RotatingFront/AllTurning.md)的初始几何。沿自由弹性流保持这些性质仍需双端演化的存在定理。

## 如何检验闭合

1. [两段曲率](../../LengthGrowth/TwoEnds/SmoothArc.lean)在中心的一整个邻域内都等于原剖面，在两端附近为常数。[偶反射](../../LengthGrowth/TwoEnds/SmoothReturn.lean)因此在接缝处保持光滑。
2. 令右接缝的切角为零。[去程和返回弧的切角](../../LengthGrowth/TwoEnds/HalfAngles.lean)互为相反数，结合初始弯角条件即得[总转角](../../LengthGrowth/TwoEnds/PeriodLift.lean)。
3. [共同反射轴](../../LengthGrowth/TwoEnds/HorizontalClose.lean)使去程的水平位移为零。返回弧的纵向位移和去程相消，故[两坐标的整周期积分](../../LengthGrowth/TwoEnds/MeanTangent.lean)都为零。
4. [积分得到坐标](../../LengthGrowth/TwoEnds/DrawLoop.lean)后，[从坐标复核弧长和曲率](../../LengthGrowth/TwoEnds/PlaneImmersion.lean)，再用[六零点判据](../DoubleCount/README.zh.md)。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.InitialLoopsAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 798 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/InitialLoopsAudit.lean)覆盖本次导入的 `LengthGrowth` 中 8597 个声明，其中 6442 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
