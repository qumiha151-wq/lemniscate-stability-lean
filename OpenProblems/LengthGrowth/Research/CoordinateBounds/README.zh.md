# 移动区间上的一致差值估计

[`Gauge.gap_power`](../../LengthGrowth/TwoEnds/InverseVariation.lean) 同时处理二阶、四阶及任意自然数次幂的逆雅可比。固定剖面和权重 $\eta>0$，令

$$
r=e^{-R/1024},\qquad m=\sqrt R\, r,\qquad d=\|x-y\|/r.
$$

取 $\|x\|,\|y\|\le r$，单臂的初始参考长度在 $[R/2,2R]$ 内。假设[单臂线性映射](../../LengthGrowth/TwoEnds/SignedArms.lean)的范数至多 $C\sqrt R$。对充分大的 $R$，各次幂都满足

$$
|1-J_x^{-q}|\le B_q m,\qquad
|J_x^{-q}-J_y^{-q}|\le B_q m d .
$$

常数与时间、空间位置和输入无关。这里下标 $x,y$ 表示选用哪组输入。

## 估计如何传递

[`Control`](../../LengthGrowth/TwoEnds/UniformControl.lean) 记录函数对时空连续，并且在尺度 $U$ 下满足三个不等式

$$
|F_x|,|F_y|\le B U,\qquad |F_x-F_y|\le B U d.
$$

- [乘积与倒数](../../LengthGrowth/TwoEnds/ControlOperations.lean)按乘积法则处理差值。正分母有统一下界 $1/2$。
- [沿臂积分](../../LengthGrowth/TwoEnds/ControlIntegral.lean)至多多出长度 $L$。读出中心值或端点值保持原尺度。
- [曲率与位移](../../LengthGrowth/TwoEnds/ControlInputs.lean)分别具有尺度 $me^{-\eta t}$ 和 $m$。这一区别决定了非局部余项的两种衰减率。

[`eventual_strip`](../../LengthGrowth/TwoEnds/MovingStrip.lean) 给出所需的小量条件。[`Strip.jacobian`](../../LengthGrowth/TwoEnds/MovingStrip.lean) 据此排除坐标退化。

## 接续证明

[原函数余项的时间衰减](../PrimitiveBoundsTime/README.zh.md)分别估计中心项和端点速度。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.CoordinateBoundsAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1019 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/CoordinateBoundsAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 2634 个声明，其中 1827 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
