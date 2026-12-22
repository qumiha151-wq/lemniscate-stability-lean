# 非线性余项的临界估计

[`critical_bound`](../../Migration/Carrier/TraceSpace/CriticalBound.lean) 对曲线方程中实际出现的表达式给出统一差值界。设背景导数数据 $Z$ 及斜率倒数的四阶傅里叶范数有共同上界 $K\ge1$。冻结主系数 $\alpha=|Z_1|^{-4}$，记

$$
\mathcal R(P)=(|P_1|^{-4}-\alpha)P_4+\operatorname{lower}(P).
$$

这里 $P$ 是更新后的空间导数数据，$\operatorname{lower}$ 包含弯曲、切向和长度惩罚项。对两份修正 $u,v$，在每个 $i=0,1,2,3$ 上，要求它们的 $i+1$ 阶空间导数有总量至多 $\delta$ 的 $i$ 阶展开，相应差值乘实权 $W$ 后的展开总量至多为 $\rho$。

若 $R>0$、$L\ge2$、$0\le\delta\le1/2$ 且 $16K\delta\le1/2$，则修正后的斜率处处非零，并且

$$
J_{1,R}\big(W(\mathcal R(Z+Du)-\mathcal R(Z+Dv))\big)
  \le C(K)(L^{-1}+\delta)\rho .
$$

$Du$ 在此代表从一阶到四阶的导数列，切向和惩罚参数保持不变。常数与 $L,R$、周期、时间区间和实权无关。

## 小量来自哪里

* [`TripleTest.product`](../../Migration/Carrier/TraceSpace/CriticalProducts.lean) 区分差值乘光滑背景和差值乘另一扰动。前者在补足阶数时获得 $L^{-1}$，后者直接保留 $\delta$。
* [`tame_parts`](../../Migration/Carrier/TraceSpace/CurvatureProducts.lean) 从斜率起算阶数，逐项核对曲率表达式。二阶与三阶导数的乘积、二阶导数的立方均达到三阶，仍保留上述小量。
* [`principal_difference`](../../Migration/Carrier/TraceSpace/CriticalBound.lean) 单独处理四阶项。四阶导数之差乘小系数，系数之差乘背景或扰动的四阶导数。两者都使用[导数和倒数估计](../GradedJets/README.zh.md)。

此处给出压缩估计的非线性部分，尚需处理非零初值并构造实际运动。

## 接续证明

[非零初值的一阶稳定性](../LowTraceStability/README.zh.md)构造带非零初值的精确修正，证明稳定常数与初始五阶范数无关。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TraceSpace.CriticalBoundAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 797 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TraceSpace/CriticalBoundAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TraceSpace` 中 334 个声明，其中 233 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
