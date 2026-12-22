# 等速运动与连续速度

[`balanced_choice`](../../Migration/Carrier/ArcGauge/BalancedMotion.lean) 对三段拼接的自由运动选出一个连续移动的原点，使新参数下的每条曲线具有相同的像集、周期 $2\pi$ 和常空间速度 $\lambda=L/(2\pi)$。新曲线的时间导数在整个闭时间段上联合连续，包括两个接缝。端点取单侧导数。

## 如何跟随一个弧长标记

令 $u(t,x)=\ell(t,x)/\lambda(t)$，$p(t,\cdot)$ 是它的逆。用移动标记 $p(t,y+w(t))$ 读出新曲线的位置。由严格单调和整圈的平移公式，逆映射全局存在且连续。[`point_time`](../../Migration/Carrier/ArcGauge/MovingLabels.lean) 用空间导数的线段平均证明隐式求导公式，只需在原曲线上逐点求时间导数。

## 如何消去接缝处的切向跳跃

定义
$$
 F(t,x)=\int_0^x k V_{\rm n}|X_z|\,dz+u(t,x)\lambda'(t),
 \qquad \bar F(t)=\frac1{2\pi}\int_0^{2\pi} F(t,p(t,y))\,dy .
$$
在每段内令 $w'=-(\langle T,V\rangle(t,0)+\bar F)/\lambda$，并把上一段结束时的相位作为下一段的初值。于是新曲线的速度是 $V_{\rm n}N+(F-\bar F)T$，所有量都在移动标记处取值。该公式消去了旧参数的切向速度。`global_phase` 把这三个选择接起来，因此新速度在接缝左右一致。

这里只处理参数与速度。空间高阶导数的保留和正时间的光滑性还需要后续证明。

## 接续证明

[等速方程与严格间隙](../EqualPassage/README.zh.md)把弯曲力与速度写成新曲线的量，严格保留初始长度和原来的分隔余量。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ArcGauge.BalancedMotionAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 821 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ArcGauge/BalancedMotionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ArcGauge` 中 156 个声明，其中 122 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
