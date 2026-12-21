# 原函数和坐标速度的时间衰减

记 $r=e^{-R/1024}$，$m=\sqrt R\,r$，$d=\|x-y\|/r$。在[统一的输入球](../CoordinateBounds/README.zh.md)上，取单臂长度 $L=L(t)$。[原函数分解](../PrimitiveSplit/README.zh.md)中的各项满足下表。每个尺度乘上与 $R,n,t,x,y$ 无关的常数即可控制绝对值，再乘 $d$ 即可控制两组输入之差。

| 量 | 尺度 | Lean 证明 |
|---|---|---|
| 线性项 $\mathcal G_Kv$ | $Lme^{-\eta t}$ | [`linear`](../../LengthGrowth/TwoEnds/ControlVariation.lean) |
| 含两个扰动因子的项 $Q$ | $Lm^2e^{-2\eta t}$ | [`pure`](../../LengthGrowth/TwoEnds/PureBounds.lean) |
| 坐标变化项 $T$ 及 $R_G=Q+T$ | $Lm^2e^{-\eta t}$ | [`outer` 与 `remainder`](../../LengthGrowth/TwoEnds/BoundaryBounds.lean) |
| $K'R_G=K'Q$ | $Lm^2e^{-2\eta t}$ | [`centerTerm`](../../LengthGrowth/TwoEnds/BoundaryBounds.lean) |
| 代回长度方程后的坐标速度 | $Rm$ | [`transport`](../../LengthGrowth/TwoEnds/ControlTransport.lean) |

这些是为闭合压缩映射选取的上界，未追求 $R$ 的最小幂次。

## 端点

[`Strip.absorb`](../../LengthGrowth/TwoEnds/AbsorbLength.lean) 给出 $L(t)e^{-\delta t}\le (2+\omega/\delta)R$。取 $\delta=\eta/4$，可以一面吸收长度增长，一面保留可平方积分的衰减。

设 $q_x=-e^{\eta t/2} R_G(x,t,L(t))$。[`speed_estimate`](../../LengthGrowth/TwoEnds/SpeedDifference.lean) 证明 $q_0=0$，$q_x$ 连续，并给出

$$
|q_x(t)|\le B R m^2 e^{-\eta t/4},\qquad
|q_x(t)-q_y(t)|\le B R m^2 d\,e^{-\eta t/4}.
$$

非线性速度输入只需要一个时间衰减因子，乘上 $K'$ 的曲率受迫项则需要两个。两个结论都来自同一个原函数分解。

## 接续证明

[两端的非线性长度方程](../NonlinearLengths/README.zh.md)把逐时界用于完整的速度与初始闭合方程。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.PrimitiveBoundsTimeAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1027 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/PrimitiveBoundsTimeAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 2680 个声明，其中 1870 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
