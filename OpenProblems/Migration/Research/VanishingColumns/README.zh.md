# 从一阶频率增益到伴随解的空间正则性

一个指标 $j$ 包含分量和整数频率 $m_j$。记 $\rho_j=1+|m_j|$。[`MatrixBound p q`](../../Migration/Carrier/Macro/RapidMatrix.lean) 要求对每个阶数 $k$，存在第 $k$ 阶加权可和的非负列 $M$，使得

$$
\rho_j^p Z_{ij}\le M(m_i-m_j)\rho_j^q .
$$

它同时给出原算子的加权列和估计、[转置方向](../../Migration/Carrier/Macro/BackColumn.lean)的逐点估计。两个分量只在常数里产生因子 2。

## 一阶增益如何反复使用

假设 $\|K_{ij}f\|\le Z_{ij}\|f\|$ 且 $Z$ 满足 `MatrixBound 1 0`。设一致有界的泛函族满足
$W_j(f)=-\sum_i W_i(K_{ij}f)$。[`dual_gain`](../../Migration/Carrier/Macro/SmoothingAdjoint.lean) 归纳证明 $\sup_j\rho_j^k\|W_j\|<\infty$ 对每个自然数 $k$ 都成立。第 $k+1$ 步只用前一步的界和系数矩，允许常数随阶数变化。

## 从泛函到空间导数

当原微分算子的空间矩阵 $A$ 满足二阶增长界 `MatrixBound 0 2` 时，[`column_decay`、`profile_decay` 和 `adj_decay`](../../Migration/Carrier/Macro/ColumnDecay.lean) 依次给出[连续表示](../ClassicalAdjoint/README.zh.md)所需的三个绝对收敛条件，同时保留所有阶的衰减。

由于配对是双线性的，[空间重建](../../Migration/Carrier/Macro/DualSeries.lean)取反向频率。Lean 验证了还原系数的公式、联合连续性、逐项求导，以及[混合导数的两个求导顺序](../../Migration/Carrier/Macro/DualField.lean)。[`erase_zero`](../../Migration/Carrier/Macro/VanishingColumns.lean) 随即将泛函消失归结到重建后方程的低阶项估计。

这里的一阶增益和低阶项控制是明确的假设。对具体算子还需分别验证。

## 接续证明

[核对具体二阶系统的伴随方程](../AdjointControl/README.zh.md)对第 9 节的对角主部逐项验证低阶估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Macro.VanishingColumnsAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 322 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Macro/VanishingColumnsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Macro` 中 329 个声明，其中 235 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
