# 六个简单拐点与对数长度增长

[`six_inflections`](../../LengthGrowth/Inflections/SixInflections.lean)给出一条转数为零的时空光滑闭浸入自由弹性流，速度沿法线。每个 $t\ge0$，曲率在任意完整的半开参数周期内**恰有六个零点**，每个零点的一阶导数都非零。同时

$$\lim_{t\to\infty}\frac{L(t)}{t^{1/4}\log t}
=2\cdot 2^{1/4}\omega,\qquad 0.115035<\omega<0.115036.$$

所以，即使拐点数固定，长度仍可超过四次根量级。这里按参数计数，曲线允许自交。这个定理处理[指定转数研究稿](../RotatingFront/AllTurning.md)中的零转数情形。

## 六个点怎样出现

[单调权重](../ProfileZeros/README.zh.md)和[演化估计](../QuarterZeros/README.zh.md)保证充分晚时，四分之一弧的归一化曲率 $f$ 在 $[0,1]$ 上只有两个零点 $0,r$，其中 $0<r<1$。

| 参数区间 | 零点 | 理由 |
| --- | --- | --- |
| $[0,2)$ | $0,r,2-r$ | 在 $1$ 处反射，那里的曲率非零 |
| $[2,4)$ | $2,2+r,4-r$ | 平移 $2$ 使曲率变号 |

[半周期计数](../../LengthGrowth/Inflections/SixRoots.lean)与[起点无关性](../../LengthGrowth/Inflections/PeriodicZeros.lean)给出总数。[`SixSimple`](../../LengthGrowth/Inflections/SimpleMirror.lean)要求每个零点的通常导数非零。由于参数速度处处为正，这也意味着弧长导数非零。

## 还原实际曲线流

[去掉切向速度](../../LengthGrowth/Inflections/RelabelRoots.lean)用到一个严格递增的参数变换，满足 $Z(u+4)=Z(u)+4$。它在完整半开周期之间给出双射，导数为正。尺度因子也处处为正，因此零点总数和简单性均保持。

[平移时间原点](../../LengthGrowth/Inflections/Translation.lean)后，新初值已在计数稳定的区间内。平移后的精确长度公式只改变尺度中常数项，不改变前面的正极限。

## 接续证明

[弯曲能量与最大曲率](../EnergyPeaks/README.zh.md)给出同一条流的三个极限及两条渐近式的常数项。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.Inflections.SixFlowAudit`。本组 7 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 763 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/Inflections/SixFlowAudit.lean)覆盖本次导入的 `LengthGrowth` 中 8269 个声明，其中 6227 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
