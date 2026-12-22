# 四阶主项与三阶余项

[`semilinear`](../../Migration/Carrier/Smoothing/ScalarDiffusion.lean) 把等速方程写成
$$
 X_t=-\lambda^{-4} X_{xxxx}+R,\qquad
 R=(\kappa k-3k^3/2)N+(Q-4kk_s)T .
$$
这里 $\lambda=L/(2\pi)$，$k_s$ 表示按弧长求导。最高阶项的系数与空间位置无关，在每个紧时间段上严格为正。

## 如何消去积分中的最高阶导数

设 $G$ 是零平均切向速度。它的导数 $G_x=\lambda k(\kappa k-k_{ss}-k^3/2)+\lambda'$ 含四阶空间导数。取 $Q=G+kk_s$。乘积求导恰好抵消 $kk_{ss}$，于是
$$
 Q_x=\lambda(k_s^2+\kappa k^2-k^4/2)+\lambda' .
$$
`potential_d` 证明这个恒等式。`mean_cost` 对整圈积分，得到只含曲线前三阶空间导数的长度变化公式。

## 为什么余项只消耗三阶

在时间段 $I$ 上用加权绝对收敛条件
$$
 \sum_{n\in\mathbb Z}(1+|n|)^j\sup_{t\in I}|\widehat f(t,n)|<\infty .
$$
[`initial_order`](../../Migration/Carrier/Smoothing/SlabMoments.lean) 从已有的五阶连续空间导数出发，得到 $j=3$。`primitive_gain` 单独控制常数项，在非零频率上从导数的 $j$ 阶估计得到原函数的 $j+1$ 阶估计。

[`remainder_order`](../../Migration/Carrier/Smoothing/ThirdOrderBound.lean) 对任意自然数 $j$ 证明，若 $X$ 满足 $j+3$ 阶条件，则 $R$ 满足 $j$ 阶条件。关键是先对 $Q_x$ 使用乘积估计，再用原函数引理处理 $Q$。要让空间正则性逐阶提高，还需证明四阶主项在正时间的增益。

## 接续证明

[正时间的任意阶空间正则性](../PositiveTimeSpace/README.zh.md)对时间乘子修正后的各频率取最大值，得到四阶增益，迭代至任意阶。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Smoothing.ThirdOrderBoundAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 827 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Smoothing/ThirdOrderBoundAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Smoothing` 中 94 个声明，其中 86 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
