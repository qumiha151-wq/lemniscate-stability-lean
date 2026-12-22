# 任意慢频率输入的演化方程

[`Rate.superposition`](../../Migration/Carrier/Evolution/SlowSuperposition.lean) 给出式 (10.8) 在一个固定谱值 $\nu$ 上的解。慢变量是圆周上的连续变量，允许无限多个傅里叶频率。

取 $k\ge 0$，记 $w(n)=1+|n|$。设 $x=(x_i)_{i\in\mathbb Z}$ 满足 $\sum_i w(i)^k\|x_i\|_{L^1}<\infty$。用[上一步](../CommonBounds/README.zh.md)的响应算子 $T$ 定义

$$
y_n=\sum_i T_{n-i} x_i .
$$

[这个和](../../Migration/Carrier/Evolution/SlowSolution.lean)在连续路径空间中收敛，且 $\sum_n w(n)^k\|y_n\|_\infty<\infty$。若 $\nu\ge0$，每项在左端取零。若 $\nu<0$，每项在右端取零。两种情况都满足

$$
y_n(t)-y_n(s)=\int_s^t \left[x_n(u)-\nu\sum_m c_m(u)y_{n-m}(u)\right]\,du,
$$

其中 $c_m(u)$ 是 $c(\sigma u,\cdot)$ 的第 $m$ 个傅里叶系数。

## 换序为什么成立

* [单个输入](../../Migration/Carrier/Evolution/ProductEntry.lean)的乘积公式先在连续路径上验证，再用有界线性算子级数延拓到一般 $L^1$ 等价类。
* [卷积估计](../../Migration/Carrier/Evolution/WeightedConvolution.lean)用 $w(n)\le w(n-i)w(i)$，可直接复用换基的绝对和估计。
* [`Rate.solve_product`](../../Migration/Carrier/Evolution/SlowSuperposition.lean) 用 $\sum_m\|c_m\|_\infty<\infty$、输入绝对可和及响应的共同上界证明二重级数绝对收敛。换序后得到的正是上式的积分项。

这一步不要求 $\nu$ 远离零。跨越所有谱值的四阶估计还需使用谱隙。

## 接续证明

[两种时间范数下的同一逆算子](../ChannelAgreement/README.zh.md)给出四阶增益和不依赖谱隙的导数估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Evolution.SlowSuperpositionAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 140 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Evolution/SlowSuperpositionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Evolution` 中 333 个声明，其中 247 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
