# 式（3.1）的厚度条件

[`Parameters.controls`](../../Migration/Carrier/SlowHeat/ThinWindow.lean) 将[奇热解的斜率](../OddHeat/README.zh.md)、[正延拓](../ExtendedThickness/README.zh.md)、[对数导数](../LogThickness/README.zh.md)与[积分偏差](../LogDeviation/README.zh.md)合并。给定任意有限阶数 $J$，存在一个统一频率阈值。对高于该阈值的所有实数 $n$、$0\le\kappa\le10^{-4}$，取
$$
 \lambda=n^{-\kappa},\quad e=n^{-1}\lambda^{7/2},\quad
 D_*=n^{-0.78},\quad m=\lceil n^{0.23}\rceil .
$$
定理给出光滑截断的实例，也允许任何满足已列条件的递减系数。所有小数指数都用精确有理数计算。

## 得到的控制

`Parameters.Control` 中的厚度 $d$ 在 $t\le0$ 上就是热解在转弯处的斜率。它在实轴上为 $C^J$，有共同的两端极限 $d_\infty$，且
$$
 n^{-1.01}\le d(t)\le n^{-0.77},\qquad
 \int_{\mathbb R}|\log d-\log d_\infty|\le C.
$$
对 $1\le j\le J$，有
$$
 \|\partial_t^j\log d\|_\infty+\|\partial_t^j\log d\|_1\le C_j n^{0.47j},
 \qquad \|(\log d)'\|_1\le C_1\log n .
$$
常数与 $n,\kappa$ 以及截断的具体形状无关。第 3 节的变系数线性逆还需另行构造。

## 接续证明

[热模态的精确傅里叶变换](../HeatMultiplier/README.zh.md)将两侧的时间积分化成有限个有理式，并证明加权导数的移频等式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SlowHeat.ThinWindowAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 13 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SlowHeat/ThinWindowAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SlowHeat` 中 280 个声明，其中 215 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
