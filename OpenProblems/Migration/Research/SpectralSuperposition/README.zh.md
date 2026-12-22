# 全部谱值的加权估计

[`Rate.Family.gain` 和 `Rate.Family.speed`](../../Migration/Carrier/Evolution/SpectralGain.lean) 允许任意指标集上的实谱值族 $\mu_i$。对每个慢频率 $n$ 和谱指标 $i$，系数 $x_{ni}$ 取值于时间空间 $E$。记

$$
\|x\|_{k,j;E}
=\sum_n (1+|n|)^k\sum_i(1+|\mu_i|^{1/4})^j\|x_{ni}\|_E .
$$

取 $k=0$ 即为式 (10.8) 中不加慢频率权重的情形。保留任意非负整数 $k$ 也能估计高频尾部。

[换序等式](../../Migration/Carrier/Evolution/MixedFlip.lean)把逐个慢频率的谱展开转成逐个谱值的时间演化，范数完全相同。对固定 $i$ 应用[单通道估计](../ChannelAgreement/README.zh.md)，然后用[加权求和](../../Migration/Carrier/Evolution/MixedColumns.lean)合并。无需截断谱，也没有依赖谱值个数的常数。

## 解与导数

令 $y$ 为[各通道的连续解](../../Migration/Carrier/Evolution/SpectralFamily.lean)。在每个有非零输入的通道要求 $|\mu_i|\ge\delta>0$。对 $E=L^1$ 或 $C$，得到

$$
\|y\|_{k,j+4;E}\le C_4\|x\|_{k,j;E},
\qquad
\|\partial_\tau y\|_{k,j;E}\le C_1\|x\|_{k,j;E}.
$$

只有第一项需要谱隙。另有[从时间积分到连续路径的估计](../../Migration/Carrier/Evolution/SpectralTrace.lean) $\|y\|_{k,j;C}\le H\|x\|_{k,j;L^1}$。所有常数与时间区间长度无关。

[谱乘法](../../Migration/Carrier/Evolution/SpectralAction.lean)消耗至多四阶权重，故 $(\mu_i y_{ni})_{n,i}$ 也在原空间中。[线性性与算子估计](../../Migration/Carrier/Evolution/SpectralSuperposition.lean)同时保留。

## 接续证明

[从谱方程回到傅里叶方程](../RestoreEquation/README.zh.md)在傅里叶坐标中还原积分方程和时间乘积。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Evolution.SpectralSuperpositionAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 158 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Evolution/SpectralSuperpositionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Evolution` 中 453 个声明，其中 324 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
