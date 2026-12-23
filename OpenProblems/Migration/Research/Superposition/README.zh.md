# 热模态的绝对叠加与函数值反演

[`Records.series`、`Records.signal_sum`、`Records.bochner`](../../Migration/Carrier/HeatFourier/Superposition.lean) 把[单模态估计](../HeatSpectrum/README.zh.md)推广到任意可数族。若每一项的连续密度满足
$$
 |U_i(\xi,q)|\le A_i E_K(\xi),\qquad \sum_i A_i <\infty ,
$$
且反演得到 $e^{-\alpha t}f_i(t,q)$，那么当 $K\ge1$ 且 $N\ge2$ 时，密度之和关于 $(\xi,q)$ 联合连续，具有常数 $\sum_i A_i$ 的同一估计。原函数级数在每个 $(t,q)$ 绝对收敛，反演与求和次序可交换。

## 空间范数

在任意紧空间 $X$ 上选连续角度参数 $\phi:X\to\mathbb R$。将总密度取在 $q=\phi(x)$ 上，就得到取值于 $C(X,\mathbb C)$ 的连续绝对可积密度，逐点反演等式在 Bochner 积分下成立。取 $X=Q$ 与自然包含映射即可使用第 3 节所需的连续函数范数。

有限频带和乘上有界连续空间因子分别见 `Records.finite`、`Records.times`。这些结论在整条实时间轴成立。

## 接续证明

[式（4.9）的全局傅里叶估计](../OddFields/README.zh.md)给出五个全局界，并验证时间导数、转弯厚度和原热解的严格对应。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.HeatFourier.SuperpositionAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 16 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/HeatFourier/SuperpositionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.HeatFourier` 中 77 个声明，其中 63 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
