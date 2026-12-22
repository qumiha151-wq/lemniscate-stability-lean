# 同一条初始曲线上的严格分离

[`separation_family`](../../Migration/Carrier/Macroscopic/SeparationFamily.lean) 把[初始几何](../EmbeddedRelease/README.zh.md)、[两段之间的初值传递](../TraceHandoff/README.zh.md)和[第二段比较](../SecondComparison/README.zh.md)用于同一批轨道。

## 假设和结论

设 $Y$ 是光滑、正则、每一时刻均无自交的相位解，$X$ 是从 $Y(0)$ 出发的光滑正则自由参考流。取早期相位时刻 $\alpha$、宏观终点 $S$ 和单位方向 $\nu$，假设

$$
 B\,L(Y(\alpha))/b < g_\nu(Y(\alpha), X(S)).
$$

这里 $b$ 是平均前进速度。另一个假设是存在任意小的正离开量，使相应的单周期初值有满足 `Relaxation` 的向前解。

在这些条件下，可以先选统一的时间、分隔线和正余量 $\delta$，再取足够大的任意整数 $n$。所得初始闭曲线 $\Gamma_n$ 没有自交，且

$$
 L(\Gamma_n)\longrightarrow L(Y(\alpha))/b,\qquad
 g_\nu(\Gamma_n,V(S)) > B\,L(\Gamma_n)+\delta .
$$

`Separated` 中的 `Gap.Window` 给出上式及同一条分隔线。即使改变后两段的小惩罚系数，也可以保留这些选择。

## 单位和接缝

[`Separated.in_units`](../../Migration/Carrier/Macroscopic/CommonUnits.lean) 把三个开时间段都写成 $2\pi$ 周期的运动。前两段采用

$$
 \widetilde U(t,x)=k^{-1}U(k^4t,nx),\qquad k=nb .
$$

`replay_defect` 证明法向残差乘以 $k^3$，曲率乘以 $k$。因此微观惩罚系数 $\kappa/k^2$ 对应宏观系数 $\kappa$。每个接缝的末态和下一段的初值逐点相等。

**范围。** 最早的长时间段始终是自由流。取 $\kappa=0$ 时，三段在各自内部满足同一个自由流方程。取 $\kappa\ne0$ 时，只有后两段带惩罚。仅靠接缝等式不能推出整条轨道在接缝处光滑。相位分离假设和单周期松弛也仍待构造。

## 接续证明

[到时间端点的联合正则性](../TracedComparisons/README.zh.md)把五阶空间导数和各段的时间导数连续延伸到端点。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Macroscopic.CommonUnitsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 808 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Macroscopic/CommonUnitsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Macroscopic` 中 223 个声明，其中 158 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
