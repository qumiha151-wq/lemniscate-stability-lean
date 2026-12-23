# 对每条正则周期曲线，单胞松弛条件自动成立

[`cell_exit`](../../Migration/Carrier/Flattening/AutomaticExit.lean) 证明，对任意光滑、处处正则的 $2\pi$ 周期曲线 $\gamma$，`NormalFlow.CellExit γ` 都成立。无需事先知道宏观曲线的形状或采样次数。

## 选择顺序

1. [`branch_forward`](../../Migration/Carrier/AffineCell/GlobalRelease.lean) 给每个匹配切点一个正向自由单胞 $Z$，初始标记与离开轨迹逐点相等。
2. [`joint_vector`](../../Migration/Carrier/Flattening/ReciprocalFlow.lean) 控制等速解在时间无穷远处的斜率。$Z$ 从 $t=2$ 起等于这个解。故 $G(s,x)=Z_x(1/s,x)$ 在 $s=0$ 光滑延拓为常数 $b$，其中 $b$ 是端点位移除以 $2\pi$。
3. `slope_tail` 对时间变量做一次光滑除法，得到周期函数 $U$，使
$$
 Z_x(t,x)-b=t^{-1}U(t^{-1},x).
$$
4. 给定 $\gamma$ 后，[`fast_bound`](../../Migration/Carrier/Macroscopic/TraceHandoff.lean) 给出加上局部转动与时间伸缩后的快导数估计 $C/t$。`coupled_exit` 中的常数可以依赖 $\gamma$ 和切点，对所有正整数采样次数同时有效。

## 整体迁移还需要什么

`switch_of_curves` 自动补齐了[切换定理](../SingleSwitch/README.zh.md)中的单胞条件。`separation` 将自由流的结论化为两条宏观曲线的构造。

* 一条由简单闭曲线组成的相位轨迹，在较早的一端长度趋于零，并收缩到某一点。
* 一条从相位轨迹末态出发的普通自由弹性流。在某个正时刻，整条曲线沿某一方向严格越过那个收缩点。

一旦这两条曲线存在，就能指定任意初始长度和任意大的间隔。这里证明了由此推出结论的定理。两条曲线共同满足这些条件的存在性仍需证明。

## 接续证明

[任意转角增量的局部演化](../LiftedLaunch/README.zh.md)将周期角度的存在性证明推广到任意转角增量。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Flattening.AutomaticExitAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1281 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Flattening/AutomaticExitAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Flattening` 中 159 个声明，其中 137 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
