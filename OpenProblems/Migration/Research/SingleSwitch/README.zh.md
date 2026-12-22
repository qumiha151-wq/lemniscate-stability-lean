# 一次切换与任意大的相对间隔

[`Switch.unbounded`](../../Migration/Carrier/NormalFlow/SingleSwitch.lean) 给出一个与目标间隔无关的充分条件。若有一个 `Switch`，则对任意 $L>0$ 和 $H\in\mathbb R$，存在一条光滑的纯法向自由流，初始曲线嵌入、长度恰为 $L$，整条曲线从横轴上方到达下方，沿负竖直方向的间隔严格大于 $H$。

## 还需给出什么

1. 一段相位运动 $Y$，每段相关的紧时间区间上满足光滑性、浸入性、相位方程和简单性。在较早端，长度趋于零且一个标记趋于 $\zeta$。不要求这个端点在相位时间中是有限的。
2. 从 $Y(0)$ 出发的光滑参考自由流 $X$，在某个 $S>0$，整个 $X(S)$ 沿单位方向 $\nu$ 严格越过 $\zeta$ 的投影。
3. `CellExit` 要求一条不稳定分支在任意小的正截断尺度上都能找到满足释放与松弛条件的单胞演化。只需一列这样的尺度。

这里证明的是由这些输入推出结论。尚未构造同时满足三项的实例。

## 为什么一次就够

任取观察时刻 $\alpha$。曲线上各点相对一个标记的距离至多为全长，因此
$$
 \max_x \langle\nu,Y(\alpha,x)\rangle
 \le \langle\nu,Y(\alpha,0)\rangle+L(Y(\alpha)).
$$
给定任意 $B$，`Shrinking.choose` 把 $\alpha$ 推向收缩端，使参考间隔大于 $B L(Y(\alpha))/\mathrm{drift}$。`from_history` 在这段固定的紧区间上构造严格穿越，并使实际初始长度任意接近 $L(Y(\alpha))/\mathrm{drift}$。最后用相似变换精确指定长度。

## 怎样消去切向速度

[`inside_window`](../../Migration/Carrier/NormalFlow/PureEvolution.lean) 将两次观察稍向内移，保留分隔线和严格余量，起点长度与弯曲能的改变量可以任意小。记等速运动的切向速度为 $G$。在内部区间解
$$
 q_t=-\frac{G(t,q)}{|X_x(t,q)|},\qquad q(0,x)=x .
$$
[`smooth_characteristics`](../../Migration/Carrier/NormalFlow/Characteristics.lean) 用两条特征之间的平均斜率证明标记的导数严格为正，并证明联合光滑性和周期平移关系。`pure_interval` 沿这些标记重写运动，链式法则恰好消去切向速度。`normal_passage` 把这一步应用到有两个接缝的实际自由流。

## 惩罚系数与转数

[同一条运动的所有有向遍历](../../../PenalizedMigration/Research/CommonSwitch/README.zh.md)在惩罚流项目中从同一组条件推出有界系数区间的统一结论。

## 接续证明

[带周期位移的单胞怎样延拓到所有正时间](../EternalAngle/README.zh.md)直接从角度与能量屏障控制半径、实际时间和耗散。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.NormalFlow.SingleSwitchAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 909 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/NormalFlow/SingleSwitchAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.NormalFlow` 中 94 个声明，其中 61 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
