# 从修正半径到式（4.2）的三个阈值

[`radius_form` 和 `room`](../../Migration/Carrier/Correction/CorrectionRadius.lean) 使用同一个参数 $\tau=\lambda^{1/8}$：
$$
 e=\lambda^{7/2}/n,\qquad r_*=e\tau^2=\lambda^{15/4}/n.
$$
令 $A=C(1+\log n)^p$，其中 $C\ge0$ 和自然数 $p$ 固定。对每个固定 $\kappa>0$，有 $A\tau\to0$。由于 $ne\le1$，对充分大的 $n$ 同时得到
$$
 Ar_*\le e/\pi,\qquad 2Ar_*\le e\tau,\qquad
 (n+1/e)Ar_*\le\tau .
$$
第一项使[两层分离](../PastEmbedding/README.zh.md)至少为 $e\sin q$，第二项给高度和斜率分别留出一半预算，第三项容许二阶导数付出 $n+1/e$ 的因子。

`radius_ge_fast` 另证 $\lambda/n^2\le r_*$，可将脉冲终值的快速余项并入同一尺度。这些是误差阈值，尚需对实际修正证明相应的导数估计。

## 接续证明

[修正估计如何推出式（4.1）和（4.2）](../TerminalTarget/README.zh.md)把修正与快速余项合并，并从两个独立角度的估计推出上确界之和。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Correction.CorrectionRadiusAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 112 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Correction/CorrectionRadiusAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Correction` 中 43 个声明，其中 32 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
