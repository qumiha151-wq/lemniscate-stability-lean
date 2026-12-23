# 全实轴上的正厚度及其导数

将[保持正性的反射](../PositiveReflection/README.zh.md)逐项作用于厚度 $d$ 的热指数和。对预先指定的阶数 $J$，[`Band.thick_smooth`](../../Migration/Carrier/SlowHeat/ExtendedThickness.lean) 与 `Band.thick_jet` 验证得到的函数 $\widetilde d$ 在整线上是 $C^J$，且所写的导数公式就是实际的迭代导数。`Band.thick_past` 保证 $t\le0$ 时完全保留原值。

由 `Band.thick_bounds` 和 `Band.thick_range`，对 $D_*\ge0$ 有
$$
 e\le d(-|t|)\le\widetilde d(t)\le e+L_{J,0}D_* .
$$
这里 $L_{J,i}$ 只与反射阶数和导数阶数有关。

## 一个控制所有阶导数的函数

令 $M=(2m)^2$，其中 $m$ 是热频带的大小。负时间的厚度导数 $d'$ 非负。`Band.thick_control` 对 $0\le k<J$ 给出
$$
 |\widetilde d^{(k+1)}(t)|\le L_{J,k+1}M^k d'(-|t|).
$$
因此所有导数都由同一个可积函数控制。再用 $d'\le M(d-e)$，`Band.thick_relative` 给出 $e\ge0$ 时的相对导数界 $L_{J,k+1}M^{k+1}\widetilde d(t)$。这两种界分别用于时间积分和逐点估计。

## 接续证明

[厚度对数的逐点界与积分界](../LogThickness/README.zh.md)从一阶恒等式递推并保留可积上界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SlowHeat.ExtendedThicknessAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 10 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SlowHeat/ExtendedThicknessAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SlowHeat` 中 186 个声明，其中 147 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
