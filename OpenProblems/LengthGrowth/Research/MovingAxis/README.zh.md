# 从曲率重构弧段，保持同一条反射轴

[`Solution.aligned`](../../LengthGrowth/TwoEnds/MovingAxis.lean) 证明，若初始转角为 $j\pi$ 且初始水平位移为零，这两条等式在全部归一化时间 $t\ge0$ 保持。[`Aligned.velocity`](../../LengthGrowth/TwoEnds/MovingAxis.lean) 给出正时间的完整二维速度，包括端点。

## 左端点固定切向

以左端点切向为水平正方向，令 $\theta(t,z)=\int_0^z d(t)V(t,y)\,dy$。写 $F=V_{ss}+V^3/2$，$s$ 为弧长。利用[输运的空间导数](../../LengthGrowth/TwoEnds/SignedForce.lean)与[逐点曲率方程](../NeumannClassical/README.zh.md)得到

$$
 B_z=d(1/2-VF)+d',\qquad \partial_z(-F_s+VB)=\partial_t(dV).
$$

两端均有 $F_s=B=0$。由[积分守恒式](../../LengthGrowth/TwoEnds/SignedSpin.lean)可得 $\theta_t=-F_s+VB$，从而右端角度恒定。这里只用到初始角度的连续性。

## 保留左端点自身的运动

取 $T=(\cos\theta,\sin\theta)$ 和 $N=(-\sin\theta,\cos\theta)$。[积分 $dT$](../../LengthGrowth/TwoEnds/ArcDrawing.lean) 得到相对位移 $D=(X,Y)$。[空间求导](../../LengthGrowth/TwoEnds/ArcFlux.lean)再[积分](../../LengthGrowth/TwoEnds/ArcMotion.lean)给出

$$
 D_t=-FN+BT-D/2+(0,F(t,0)).
$$

[竖直平移](../../LengthGrowth/TwoEnds/EndpointHeight.lean)取 $h(1)=0$，解 $h'=-F(t,0)-h/2$。于是 $Z=(X,Y+h)$ 满足 $Z_t=-FN+BT-Z/2$。平移从正时间 $1$ 定标，只使用正时间的力。此处没有断言高阶迹在 $t=0$ 连续。

右端水平坐标满足 $X_t=-X/2$，故 $e^{t/2}X(t,1)=X(0,1)$。两端水平坐标同为零，反射轴可取固定直线 $X=0$。

## 接续证明

[初始匹配与固定轴](../EvolutionAxis/README.zh.md)证明上述两个初值由同一构造自动给出。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.MovingAxisAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1141 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/MovingAxisAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 3766 个声明，其中 2617 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
