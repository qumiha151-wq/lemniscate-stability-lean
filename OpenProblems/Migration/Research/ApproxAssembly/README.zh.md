# 不同余数类怎样合并

[`slot_injective`](../../Migration/Carrier/LongPeriod/NoncentralClasses.lean)、[`slice_norm`](../../Migration/Carrier/LongPeriod/SliceNorm.lean) 和 [`approx_finite`](../../Migration/Carrier/LongPeriod/ApproxAssembly.lean) 控制由多个相位构造的近似解之和。

## 固定一个半开区间

对每个物理频率 $q/N$，取 $l=\lfloor q/N+1/2\rfloor$，$r=q-Nl$，则 $-1/2\le r/N<1/2$。这条[唯一分解](../../Migration/Carrier/LongPeriod/Centered.lean)也适用于半整数。给定 $\eta>0$，非中心部分取 $|r/N|\ge\eta$。[紧性](../../Migration/Carrier/LongPeriod/AnnularGap.lean)给出与 $N$ 无关的正相位间隔。

令 $f^{(r)}_l=f_{r+Nl}$。非中心输入可以从这些切片[精确恢复](../../Migration/Carrier/LongPeriod/ResidueProjection.lean)。由于索引没有重复，

$$
\sum_{r}\|f^{(r)}\|_{j,p}\le 2^j |f|_{j,p}.
$$

这个因子只由权重比较产生。

## 输出可以重叠

每类求解都可能产生其他类的频率。输出只用三角不等式。[四阶算子的有界性](../../Migration/Carrier/LongPeriod/PhysicalBound.lean)保证微分和速率卷积可与[有限求和交换](../../Migration/Carrier/LongPeriod/OperatorAssembly.lean)。因此解的界和误差界都可以按照各自的输入范数相加。

[`order_series`](../../Migration/Carrier/LongPeriod/AbsoluteAssembly.lean) 还允许无穷多个具有可和范数的输出。

## 接续证明

[非中心输入的共同近似右逆](../HighInverse/README.zh.md)将非中心部分的误差统一控制在与周期成反比的量级。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.LongPeriod.ApproxAssemblyAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 248 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/LongPeriod/ApproxAssemblyAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.LongPeriod` 中 232 个声明，其中 176 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
