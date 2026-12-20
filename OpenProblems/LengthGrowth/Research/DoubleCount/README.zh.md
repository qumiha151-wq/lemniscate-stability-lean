# 双端截断和反射后的六个简单零点

[`two_end_count`](../../LengthGrowth/Inflections/TwoEndCount.lean) 对一个已经构造出的旋转剖面，同时允许左右长度 $M,L\ge384$ 和可微扰动 $u$。只要求全区间有 $|u|\le1/100$，在 $[-48,48]$ 上另有 $|u'|\le1/100$。在两端分别截断，加入扰动，再将弧反向反射。得到的周期曲率函数在**每个半开周期**恰有六个简单零点。

同文件的 `Clear.six_ends` 还允许一般递增弧坐标、材料参数重标记及非零常数倍。应用到[指定转数的流](../RotatingFront/AllTurning.md)时，仍需单独证明双端演化的存在、估计与几何闭合。

## 从三个到六个

1. [截断](../../LengthGrowth/Inflections/DoubleCut.lean)在 $|x|<48$ 不改变剖面。远端截断是剖面值与同号常数的凸组合，绝对值至少为 $1/2$。[三零点定理](../TwoSides/README.zh.md)因而原样适用。`SafeCut.roots` 允许替换为满足相同两条性质的任意截断。
2. [递增的参数变换](../../LengthGrowth/Inflections/HalfRoots.lean)在零点集合上给出双射，导数在内部严格为正。以 $[0,2]$ 为第一段，第二段用 $x\mapsto4-x$ 反向。在曲率上，平面反射与方向反转的两个负号相消。
3. [返回弧](../../LengthGrowth/Inflections/ReturnArc.lean)和去程各有三个内部零点。两处接缝都没有零点。[局部求导](../../LengthGrowth/Inflections/ReturnSimple.lean)和[整周期计数](../../LengthGrowth/Inflections/ReturnCount.lean)无需先假定接缝处的高阶光滑性。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.Inflections.DoubleCountAudit`。本组 7 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 774 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/Inflections/DoubleCountAudit.lean)覆盖本次导入的 `LengthGrowth` 中 8343 个声明，其中 6278 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
