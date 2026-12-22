# 平移相位与实际微分的误差

[`physical_eq`](../../Migration/Carrier/LongPeriod/PhysicalInterchange.lean) 和 [`physical_error`](../../Migration/Carrier/LongPeriod/PhysicalError.lean) 给出一个不使用频率截断的估计。令 $\xi=r/N$，$|\xi|\le1$。记 $\mathcal F$ 为[沿长周期曲线求和](../LineMultiplier/README.zh.md)的映射，物理导数作用于 $e^{iqx/N}$ 时乘以 $iq/N$。

固定慢频率 $m$ 后，应当把相位 $\xi$ 改为 $\xi+m/N$。记 $\mathcal J_{\rm mov}$ 为逐行使用这个新相位的算子。Lean 证明

$$
\mathcal J_{\rm phys}\mathcal F u=\mathcal F\mathcal J_{\rm mov}u,
\qquad
|\mathcal F(\mathcal J_{\rm mov}-\mathcal J_\xi)u|_j
\le \frac{C_j}{N}\|u\|_{j+4,j+3}.
$$

这里右端两个阶数分别作用于慢频率和快频率。第一个等式要处理频率重合以及无穷卷积。[指标单射](../../Migration/Carrier/LongPeriod/FastIndex.lean)使二重求和的绝对收敛直接来自输入的绝对和。

## 为什么少用一阶导数

[实际矩阵的一行](../../Migration/Carrier/LongPeriod/PhysicalRow.lean)由输出频率 $z$ 和快频率差 $t$ 确定，

$$
A(z,t)=\mathbf1_{t=0} z^4+\widehat U_t-z(z-t)\widehat V_t .
$$

[两行相减](../../Migration/Carrier/LongPeriod/RowDifference.lean)时 $\widehat U_t$ 消去。四次项和二次项都可以提出相位差 $\tau$，余下的多项式至多三次。[`diff_bound`](../../Migration/Carrier/LongPeriod/PhaseDifference.lean) 对任意实数 $\tau$ 给出

$$
\|(\mathcal J_{\xi+\tau}-\mathcal J_\xi)v\|_j
\le C'_j|\tau|(1+|\tau|)^3\|v\|_{j+3}.
$$

代入 $\tau=m/N$，使用 $|\tau|(1+|\tau|)^3\le (1+|m|)^4/N$，再对所有慢频率求和。[冻结右逆](../FrozenInverse/README.zh.md)能提供这一权重，尤其适用于仅在慢频率零行输入的余数类。

## 接续证明

[每个非中心余数类的一致误差界](../Noncentral/README.zh.md)直接用精确相位构造解，并在两种时间范数中证明误差界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LongPeriod.PhysicalErrorAudit`。本组 14 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 223 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LongPeriod/PhysicalErrorAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LongPeriod` 中 106 个声明，其中 86 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
