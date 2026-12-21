# 平移方向的低阶项和二次误差

设 $e=1/n$，慢曲线满足相位方程。记 $Z=Y_a$、$A=Z_a$，$b$ 为平稳波的平均推进量，$\kappa=3C/b$。考虑第 10 节 (10.6) 中 $h=U_x$、$j=U_{xx}$、$w=U_\tau$ 三项。它们对[五个几何输入](../FrozenVariation/README.zh.md)的贡献是

$$
 L=(h/b,j/b,0,0,w).
$$

## 一个方向需要多保留一阶

记加权方程的微分为 $\mathcal A_e$。令 $\Phi(Z,A)=\bar A/(Z\bar Z^3)$。则[主项](../../Migration/Carrier/LowSymbol.lean)为

$$
 S=N_0\cdot\left[Z\bar Z^2\big(w-\kappa D\Phi(Z,A)[eh,j]\big)\right].
$$

[`Control.low_factors`](../../Migration/Carrier/TranslationColumns.lean)给出两个光滑周期系数，精确表示

$$
 \mathcal A_e L=S+e^2 R_1(h/b)+e R_2(0,j/b,0,0,w).
$$

[`Control.low_bound`](../../Migration/Carrier/LowBound.lean)由此得到统一上界

$$
 |\mathcal A_e L-S|\le C_*\big(e^2|h/b|+|e|\max(|j/b|,|w|)\big).
$$

对很长的波，$U_x$ 的大小可以比 $U_{xx}$ 大 $n$ 倍。第一列多出的 $1/n$ 正好补偿这一损失。

## 如何单独控制第一列

[整体差值估计](../OperatorEstimate/README.zh.md)控制第二列和时间列。对第一列，在[精确展开前只改变切向乘子](../../Migration/Carrier/ColumnLaw.lean)，保持其他输入固定。平衡条件消去乘在相位残差前面的因子之导数，只留下[慢方程的一阶项](../../Migration/Carrier/ColumnBalance.lean)。再对[光滑余项](../../Migration/Carrier/ColumnSmooth.lean)求导，$e^2$ 保持不变，得到[第一列的精确等式](../../Migration/Carrier/ColumnDifferential.lean)和[算子界](../../Migration/Carrier/ColumnEstimate.lean)。

[`Horizontal.symbol_slow`](../../Migration/Carrier/LowProjection.lean)还验证了 $U=u(\kappa e^2\tau,ex)$ 时 $S/|Z|^4$ 恰好是[此前通过慢曲线扰动求出的主项](../TranslationProjection/README.zh.md)。这里仅估计三个低阶项。提升中产生的高阶空间导数和时空混合导数仍要分别控制。

## 接续证明

[平移扰动的完整导数](../MovingHorizontal/README.zh.md)把所有高阶导数纳入同一个线性映射。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TranslationColumnsAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 109 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TranslationColumnsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Modulation` 中 733 个声明，其中 558 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
