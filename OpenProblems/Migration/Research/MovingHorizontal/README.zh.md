# 平移扰动的完整导数

[`Horizontal.differential`](../../Migration/Carrier/MovingHorizontal.lean)直接对长时间近似解的加权几何方程求导，方向为任意光滑的平移试探函数 $U(x,\tau)$ 的提升。这里不预设频率支撑。

## 位置提升消掉一个导数

采用[向量修正](../FirstCorrection/README.zh.md)相应的提升，快周期函数满足 $P'=T_0-b$、$Q'=P$。直接[求导](../../Migration/Carrier/LiftFrame.lean)得

$$
 H=U+(P/b)U_x-(Q/b)U_{xx},\qquad
 H_x=(T_0/b)U_x-(Q/b)U_{xxx}.
$$

因此切向乘子 $H_x\overline{T_0}$ 中的 $U_{xx}$ 项抵消。用[乘积求导公式](../../Migration/Carrier/LiftDerivatives.lean)再求三阶，得到[五个输入的精确分解](../../Migration/Carrier/LiftSplit.lean)。

## 误差分三类

记 $\mathcal E_* = |X_x|^3(X_\tau\cdot N+F)$，$S$ 为[三个低阶项的主部](../TranslationColumns/README.zh.md)。在 $e=1/n$ 足够小、$t=\kappa e^2\tau$ 位于固定紧时间集时，存在光滑周期线性映射 $A,B,D$ 使

$$
 D\mathcal E_*[H]=S+
 e^2 A(U_x/b)+e B(0,U_{xx}/b,0,0,U_\tau)+D(q),
$$

其中

$$
 q=(U_{xxx},U_{xxxx},U_{xxxxx},U_{xxxxxx},
 \partial_\tau U_x,\partial_\tau U_{xx}).
$$

[`Horizontal.error`](../../Migration/Carrier/MovingHorizontal.lean)利用三角不等式给出总误差的界

$$
 C_*\left(e^2|U_x/b|+|e|\max(|U_{xx}/b|,|U_\tau|)+\|q\|\right).
$$

$D$ 由[显式矩阵](../../Migration/Carrier/LiftMatrix.lean)和[实际变系数微分](../../Migration/Carrier/OperatorFamilies.lean)复合而成。三个映射的所有固定阶导数在周期方块上一致有界。这一步把几何求导中的高阶项列完了。对低频支撑利用频率小量估计 $\|q\|$ 属于后面的傅里叶分析。

## 接续证明

[法向扰动的完整导数](../MovingVertical/README.zh.md)给出互补方向的精确几何导数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingHorizontalAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 118 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingHorizontalAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Modulation` 中 774 个声明，其中 591 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
