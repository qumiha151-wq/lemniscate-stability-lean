# 演化后四分之一弧的零点

[`evolving`](../../LengthGrowth/Inflections/EvolvingZeros.lean)从满足[零点分离条件](../ProfileZeros/README.zh.md)的指定旋转剖面出发，构造归一化的非线性演化解。存在一个时刻，在此之后的每个时刻，曲率在四分之一弧的起点为零，导数严格为负，在开弧上恰有一个零点，导数严格为正。另一端曲率不为零。

## 保留指定剖面

只知道某个剖面有三个简单零点、某个剖面可以产生闭曲线流，还需说明这两项结论可以用在同一条曲线上。[移动区间上的线性解](../../LengthGrowth/Inflections/FixedMoving.lean)、[满足闭合条件的初值](../../LengthGrowth/Inflections/FixedSeed.lean)和[非线性解](../../LengthGrowth/Inflections/FixedSolution.lean)都以给定的 `Matching.Front` 为参数。这样可以指定剖面，同时保留[几何极限所需的估计](../Winding/README.zh.md)。

## 只在固定区间估计导数

令 $L=R+\omega\tau$、$\ell=L+b(\tau)$，其中 $|b|\le1/2$。由[积分表示](../../LengthGrowth/Inflections/SlopeEstimate.lean)和已有的加权范数界，修正项的导数满足

$$|u_x|\le L B e^{-\eta\tau}.$$

当 $\ell\ge400$ 时，截断不改变 $[0,48]$ 上的剖面。固定参数区间上的曲率为 $W_0$，导数为 $W_1$。[坐标换算](../../LengthGrowth/Inflections/CoreDerivative.lean)给出

$$\frac{W_1(s/\ell)}{\ell}-k'(s)=\frac L\ell u_x(Ls/\ell),\qquad 0\le s\le48.$$

[右侧一致趋于零](../../LengthGrowth/Inflections/EventualSlope.lean)。结合整段上的曲率一致估计，即可使用[扰动计数定理](../../LengthGrowth/Inflections/StableQuarter.lean)，无需在漫长的圆形尾部逐点估计导数。

## 接续证明

[实际闭曲线流](../SixFlow/README.zh.md)在每个时刻恰有六个简单拐点。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.Inflections.QuarterZerosAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 664 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/Inflections/QuarterZerosAudit.lean)覆盖本次导入的 `LengthGrowth.Inflections` 中 60 个声明，其中 43 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
