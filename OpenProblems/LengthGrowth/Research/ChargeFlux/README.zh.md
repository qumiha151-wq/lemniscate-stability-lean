# 长弦估计中的时间变分和弧长换元

[目录](../LongChords/README.zh.md) · [原稿](../LongChords/VariationalChords.md) · [子弧界](../ArcStress/README.zh.md)

## 只对固定的竞争函数求导

以 $p$ 表示材料周期，$h$ 表示速度，$l$ 表示范数不超过一的实线性投影。令 $w=(k^2/2+\lambda)h$，$f=l(X)$，$J_t(u)=q^2\int|u'|+\int w(u-f)^2$。在给定时刻取极小解 $u$，固定 $u$ 和 $\rho=w(u-f)$。对相邻时刻的数据 $\tilde w,\tilde f$，
$$
 \int \left(-2\rho\tilde f-\frac{\rho^2}{\tilde w}\right)
 \le\min_v J_{\tilde t}(v)\le J_{\tilde t}(u).
$$
[`Fit.dual_le` 和 `Fit.dual_eq`](../../LengthGrowth/LongChords/ScalarSupports.lean) 证明两侧在原时刻同时取等。由此得到极小值的连续性，包含时间零。[`support_derivative`](../../LengthGrowth/LongChords/MaterialScore.lean) 在正时间对右侧求导。这个方法不要求选定的极小解关于时间可导。

## 消去外力的空间导数

[`Winner.control` 和 `Winner.spatial`](../../LengthGrowth/LongChords/ChargeFlux.lean) 分别给出全局弧长逆映射下的子弧界，以及时间导数的弧长积分上界。用 $s$ 表示弧长，$z=u-f$，$Q=l(T)$，$F=k_{ss}+k^3/2$。所用周期通量为
$$
 -z^2 k F_s+(-2zQk+z^2k_s)F .
$$
通量在整周上绝对连续，故其导数积分为零。误差平方在接触点也可导，单独的误差导数仅在几乎处处使用。最终得到
$$
 \frac{d}{dt}J_t(u)
 \le\int\left(-z^2F^2+\lambda k z^2 F+(3k^2+2\lambda)|zF|+
       4|zk_s F|+2|k F|\right)ds .
$$
左边始终固定当前时刻选出的材料函数 $u$。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ChargeFluxAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 77 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ChargeFluxAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 270 个声明，其中 211 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
