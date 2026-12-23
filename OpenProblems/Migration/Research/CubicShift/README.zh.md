# 切换高度的三阶主项和相对误差

[`Background.sharp` 和 `Background.shift_limit`](../../Migration/Carrier/EvenHeat/CubicShift.lean) 给出式（4.1）中常数项的精确极限。取 $\lambda=n^{-\kappa}$、$0<\kappa\le 1/1000$。对充分大的 $n$ 有
$$
 \left|\frac{nC_n}{\lambda^3}-\frac{m_0}{12}\right|\le C\lambda^2,\qquad
 \frac{nC_n}{\lambda^3}\longrightarrow\frac{m_0}{12}.
$$
常数和误差界适用于整个区间。`Background.shift_limit_along` 还允许 $\kappa$ 随 $n$ 变化，只需最终满足上界且 $\lambda\to0$。这里放宽的是常数项估计的范围，其他步骤仍使用各自的参数条件。

## 证明

[显式均值误差](../PulseBalance/README.zh.md)中有两项。由于 $5\kappa\le1/200$，有 $n^{-1/200}\le\lambda^5$，所以两项相加仍至多是 $\lambda^5$ 的固定倍数。除以 $\lambda^3$ 后即得结论。

利用 $m_0>0$，`Background.shift_bounds` 得到
$$
 0<\frac{m_0\lambda^3}{24n}<C_n<\frac{m_0\lambda^3}{8n}.
$$
厚度 $e$ 除以 $\lambda^3/n$ 恰为 $n^{-\kappa/2}$。`Background.base_negligible` 和 `Background.shift_dominates` 证明 $e/C_n\to0$，从而 $C_n$ 最终超过 $e$ 的任意固定倍数。

## 接续证明

[整段过去时间的背景曲线与分离余量](../PastEmbedding/README.zh.md)证明过去时间的整周期单射性、正则性、端点导数及对斜率扰动的稳定性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.EvenHeat.CubicShiftAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 110 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/EvenHeat/CubicShiftAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.EvenHeat` 中 429 个声明，其中 341 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
