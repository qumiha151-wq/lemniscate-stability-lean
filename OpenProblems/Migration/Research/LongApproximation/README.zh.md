# 长时间闭合近似解

[`Modulation.approximate`](../../Migration/Carrier/LongApproximation.lean)把第一修正的局部计算合成一条定理。输入只有紧时间集 $J$ 上光滑、正则的慢曲线 $Y(t,a)$、空间周期性，以及相位方程

$$
 Y_t=\frac{\overline{Y_{aa}}}{Z\bar Z^3},\qquad Z=Y_a .
$$

`Cyclic` 要求每个时间切片都是 $2\pi$ 周期函数。`RegularOn` 和 `Follows` 只在 $J$ 上要求光滑正则和满足方程。

## 同一条曲线上的三个结论

取 $e=1/n$，$t=\kappa\tau/n^2$，$a=x/n$，$\kappa=3C/b$。使用[显式位置公式](../FirstCorrection/README.zh.md)得到 $X_n$。存在 $N$ 和 $0<l\le H$（时间集非空时），对于所有 $n\ge N$ 和 $t\in J$，有

* $X_n(\tau,\cdot)$ 的周期为 $2\pi n$，位置对时空变量联合光滑。
* $l\le|\partial_xX_n|\le H$，从而整段时间都保持浸入。
* 每个 $k\ge 0$ 有常数 $C_k$，使实际法向速度与弹性力之和满足

$$
 \left|\partial_x^k(X_{n,\tau}\cdot N+F)\right|\le C_k/n^2 .
$$

若 $J=[-D,0]$，相应的物理时间是 $[-n^2D/\kappa,0]$。这一步没有要求曲线无自交。

## 从两个相位到物理参数

[周期性](../../Migration/Carrier/ProfilePeriods.lean)把[一个周期方块上的估计](../SmoothRemainder/README.zh.md)延拓到[任意相位](../../Migration/Carrier/GlobalProfile.lean)。[位置的导数](../../Migration/Carrier/TrackDefect.lean)恰好是 $\widetilde Z T_0$，故控制 $1/\widetilde Z$ 就得到速度下界。

对空间导数，先固定基点 $(x,t,a)$，考察[单参数路径](../../Migration/Carrier/DiagonalPath.lean) $s\mapsto (x+s,t,a+es)$。可以把整条路径的基点平移回周期方块。[固定参数的导数界](../../Migration/Carrier/DiagonalBound.lean)随后同时控制所有物理基点。最后把 $|Z|$ 乘回系数，得到[无归一化因子的估计](../../Migration/Carrier/PhysicalDefect.lean)。

这是一族近似解。误差足够小能否在整段时间上转化为精确解，仍需验证线性反演和非线性修正。

## 接续证明

[平移投影与慢方程的线性化](../TranslationProjection/README.zh.md)给出任意试探曲线的主项，验证 (10.2) 和 (10.7)。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LongApproximationAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 47 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LongApproximationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Modulation` 中 425 个声明，其中 311 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
