# 时变矩阵的乘积法则与傅里叶乘子估计

[`term_exists`](../../Migration/Carrier/MovingFrame/MatrixEntry.lean) 对任意光滑、空间周期的二阶方阵 $M(t,x)$ 和非负整数 $p+r\le q$，构造有界线性算子

$$
f\longmapsto M\partial_x^r f,\qquad
\|M\partial_x^r f\|_{p,s}\le C\|f\|_{q,s},\quad s=1,\infty.
$$

第一个下标是空间傅里叶权重阶数，第二个是时间范数。每个矩阵元的傅里叶系数有任意阶可和的一致上界。[`Term.inclusion`](../../Migration/Carrier/MovingFrame/MatrixPaths.lean) 说明两种时间空间中的构造在连续输入上相容。

[`Term.readout`](../../Migration/Carrier/MovingFrame/MatrixReadout.lean) 通过逐行卷积和傅里叶唯一性，把系数算子还原成各点的矩阵乘法。在闭时间区间上有

$$
(Mf)_x=M_x f+M f_x,\qquad
(Mf)_{xx}=M_{xx}f+2M_x f_x+M f_{xx}.
$$

[空间乘积法则](../../Migration/Carrier/MovingFrame/MatrixSpaceDeriv.lean)只用到输入具有二阶带权绝对和。在 $f$ 满足连续右端的时间积分方程时，[`Term.time`](../../Migration/Carrier/MovingFrame/MatrixTimeDeriv.lean) 还在开时间区间证明 $(Mf)_t=M_t f+M f_t$。因此主方向随时空变化产生的低阶项都可以逐项核对。

## 接续证明

[从主方向回到原坐标的连续右逆](../FrameContinuous/README.zh.md)在原坐标中得到连续输入的有界线性右逆。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingFrame.MatrixTimeDerivAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 397 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingFrame/MatrixTimeDerivAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingFrame` 中 109 个声明，其中 89 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
