# 用三个实变量研究支撑周期

[双向对应](../../SolitonClassification/Limits/ReturnEquivalence.lean) · [精确相位方程](../../SolitonClassification/Limits/PhaseTrajectory.lean) · [平均方程及余项](../../SolitonClassification/Limits/AveragedPhase.lean) · [核验记录](verification.json)

在[全局相位坐标](../PhasePeriod/README.zh.md)存在时，给定正整数 $j$，以下两件事等价。

1. 原轮廓有一个支撑周期，包含恰好 $j$ 个完整振荡。
2. 下面的三个变量在相位增加 $jP$ 后同时重复，$P$ 是振子的完整周期。

这里的周期允许是最小周期的整数倍。两个方向都针对来自实际闭合轮廓的轨道。单凭三变量方程的一个周期解，尚不能推断复原的曲线在平面中闭合。

## 变量和方程

仍用 $H=A^2$ 表示峰值应力，$w$ 表示应力比例，$m=K/\sqrt{2w}$，$v=J/w$。令 $F,G$ 表示归一化的法向力和切向分量，取

$$
X=m^2G-vF,\qquad Y=-vG-m^2 F,\qquad Z=(X,Y,w).
$$

此处 $X,Y$ 是沿应力标架的标量分量。由 $m^4+v^2=1$ 可反解 $F=-Xv-Ym^2$。在[对这两个分量求导](../../SolitonClassification/Limits/LoadCoordinates.lean)时，随 $H$ 增长的快速转动项正好消去。

令 $r=H/\sqrt 2$，$\epsilon=1/(2r)$，$\phi=rx+\phi_0$，其中 $\phi_0$ 取在 $M=1,V=0$ 的峰值截面。相位时间为 $x$，此时 $m=M(\phi)$，$v=V(\phi)$，$M'=V,\ V'=-2M^3$。记 $D=\sqrt w-\epsilon mF/w$。精确方程为

$$
Z'=\frac1D\left(
am^2+bv+Y\frac{m^2F}{w},\
bm^2-av-X\frac{m^2F}{w},\
vF\right).
$$

这里 $a,b$ 是膨胀、旋转系数。Lean 的 [`State`](../../SolitonClassification/Limits/PhaseField.lean) 把两个常数也作为导数恒为零的分量，方便比较参数不同的轨道。

反向证明先由 $D$ 的重复推出[弧长平移](../../SolitonClassification/Limits/PhaseShift.lean)，再由 $F,G$ 和 $a^2+b^2>0$ [恢复原曲线的支撑分量](../../SolitonClassification/Limits/RecoverSupport.lean)。

## 显式平均化

定义平均场

$$
\mathcal G(Z)=\frac1{\sqrt w}\left(
a\gamma-\frac{Y^2}{3w},\
b\gamma+\frac{XY}{3w},\
-\frac{2X}{3}\right).
$$

在 $Z$ 固定时，取 $\epsilon=0$ 的右端减去 $\mathcal G$，可以直接写出关于 $\phi$ 的[周期原函数](../../SolitonClassification/Limits/PhasePrimitive.lean) $\Phi$。用到的四个函数是 $\int_0^\phi(M^2-\gamma)$、$M$、$M^3/3$、$MV/3$。由振子方程，最后两个的导数分别是 $M^2V$ 和 $V^2-2/3$。

沿真实运动应用链式法则得到精确等式

$$
\frac d{dx}\left(Z-2\epsilon\Phi\right)
=\mathcal G(Z)+\epsilon\,\mathcal R.
$$

[余项](../../SolitonClassification/Limits/SmoothError.lean)在 $w>0,D\ne0$ 的区域关于振子数据、参数和状态连续可微，包含 $\epsilon=0$。这个性质让我们可以估计两个彼此十分接近的解之间的差。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.PhaseFieldAudit`。本组 16 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 389 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/PhaseFieldAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 1471 个声明，其中 1145 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
