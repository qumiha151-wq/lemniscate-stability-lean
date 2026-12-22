# 长周期水平位移的高阶估计

[`horizontal_inverse`](../../Migration/Carrier/TwoModes/HorizontalCandidate.lean) 取空间权重阶数 $j$，平滑阶数 $k\ge j+4$。常数在选择中心频带宽度 $\eta$ 和周期数 $n$ 之前就已固定。两种时间范数下都得到线性的水平位移 $U$ 与速度 $v=U_\tau$。平移输入来自[双频率空间的精确分解](../TranslationInput/README.zh.md)。

用 $F_s$ 表示双频率输入的零阶慢变量、$j$ 阶快变量范数，$s$ 是时间范数。$0\le r\le4$ 时，

$$
\|\partial_x^r v\|_{j,s}\le C\eta^r F_s,
\qquad \|\partial_x^{r+2}U\|_{j,s}\le \kappa^{-1} C\eta^r F_s.
$$

还有 $\|U_x/n\|_{j,s}\le \kappa^{-1} C F_s$ 和 $\|\partial_x^r U\|_{j,\infty}\le C\eta^r F_1$。这些估计覆盖修正后的水平位移中用到的六阶导数和混合导数。

## 平滑怎样影响方程

在所有慢频率上同时乘以 $(1+|m|/R)^{-k}$，其中 $R=\lfloor\eta n\rfloor$，要求 $1/R\le\eta$。时间导数与它可交换。[`PhysicalDerivatives`](../../Migration/Carrier/TwoModes/PhysicalDerivatives.lean) 证明两阶空间导数抵消时间尺度，额外导数的代价由平滑权重承担。

空间矩阵和右端的切向量乘子会混合不同频率。[`error_estimate`](../../Migration/Carrier/TwoModes/HorizontalChange.lean) 统一估计两个交换误差。[`Response.rows`](../../Migration/Carrier/TwoModes/HorizontalCandidate.lean) 把剩余误差写成两分量方程中的加性项，其长周期 $j$ 阶范数至多为 $\eta QF_s$。

此处的误差仍在慢变量的两分量方程中。将其转回标量法向速度以及合并全部频率还需要后续证明。

## 接续证明

[中心频带的标量误差](../CenterBalance/README.zh.md)给出转回标量后的估计，并证明平滑后的输入能精确重组。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TwoModes.HorizontalCandidateAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 559 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TwoModes/HorizontalCandidateAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TwoModes` 中 267 个声明，其中 185 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
