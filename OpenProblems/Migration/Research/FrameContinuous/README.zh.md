# 从主方向回到原坐标的连续右逆

[`Frame.Diagonalizes.continuous_inverse`](../../Migration/Carrier/MovingFrame/FrameContinuous.lean) 在 $a<b$ 上给出原坐标系中无端点约束的有界线性右逆。连续输入 $f$ 只需要零阶带权和，解 $u$ 在空间上增加两阶，且满足逐点方程

$$
u_t=A u_{xx}+B u_x+C u+f.
$$

设 $R,S$ 为光滑周期矩阵，$RS=I$ 且 $AR=R\operatorname{diag}(c,-c)$，$c$ 光滑并在闭时间区间一致为正。系数矩阵允许为复数。这里无需归一化每个特征向量。

## 低阶项从哪里来

令 $u=Rv$。[`Frame.law`](../../Migration/Carrier/MovingFrame/PrincipalFrame.lean) 将方程写成对角主部、输入 $Sf$ 和如下低阶系数。

$$
\widetilde B=S(2AR_x+BR),\qquad
\widetilde C=S(AR_{xx}+BR_x+CR-R_t).
$$

[`Diagonalizes.chain`](../../Migration/Carrier/MovingFrame/FrameIdentity.lean) 逐项核对了这个恒等式，特别是 $-R_t$ 会与 $u_t$ 中的基底导数相消。[`Diagonalizes.pull`](../../Migration/Carrier/MovingFrame/FrameMotion.lean) 将主方向上的积分方程还原到原坐标。[`Represents.classical_iff`](../../Migration/Carrier/MovingFrame/ClassicalSystem.lean) 给出逐点微分方程与傅里叶积分条件的双向对应。

这里的时间输入是连续的。推广到时间 $L^1$ 时，还需要证明连续轨迹和二阶可积解兼容。

## 接续证明

[变化主方向下的自由端右逆](../OrthogonalSystem/README.zh.md)利用稠密性恢复可积输入的方程，在原坐标中证明三项估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingFrame.FrameContinuousAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 406 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingFrame/FrameContinuousAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingFrame` 中 191 个声明，其中 126 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
