# 每个切点都能发出全时间光滑的自由单胞

[`branch_forward`](../../Migration/Carrier/AffineCell/GlobalRelease.lean) 对离开分支的每个匹配切点给出一个解 $Y$。它在整个时空平面上光滑，空间导数处处非零，满足仿射周期条件和自由弹性流的法向方程。

* 在 $t\le 0$，曲线的像与原来的离开轨迹相同。
* 在 $t=0$，两者按原标记逐点相等。这是后面比较初值时需要的等式。
* 在 $t\ge 2$，$Y$ 逐点等于由该初值构造的全局等速解。

## 零时刻为何没有接缝

[`Chart.force`](../../Migration/Carrier/AffineCell/PureJunction.lean) 证明定向换参保持弧长微分及弹性力。沿两侧的标记运动后，左右曲线满足同一条向量方程 $Y_t=-FN$。它们在零时刻相等，因而所有空间导数也相等。

[`Match.regularity`](../../Migration/Carrier/AffineCell/SmoothRelease.lean) 先把空间导数拼接成联合连续函数。此时 $-FN$ 已连续。对时间积分，在零时刻也得到向量方程。再用方程把空间正则性逐阶转化为时间正则性。

## 恢复等速标记

从 $t=1$ 到 $t=2$，以光滑截断函数 $\chi(t-1)$ 把右侧标记 $q$ 变为 $(1-\chi)q+\chi x$。空间导数是两个严格正数的凸组合。换参只改变切向速度，法向方程依然成立。选择这两个时间只为固定过渡区间。

该定理解决了正向单胞的存在和拼接。传给宏观曲线还需要控制大时间的斜率误差。

## 接续证明

[任意长时间上的空间导数界](../UniformJets/README.zh.md)用可求和的逐频上界控制角度解。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.AffineCell.GlobalReleaseAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1249 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/AffineCell/GlobalReleaseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.AffineCell` 中 440 个声明，其中 315 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
