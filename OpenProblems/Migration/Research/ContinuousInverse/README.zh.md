# 连续时间输入的精确自由端点右逆

[`Law.free_continuous`](../../Migration/Carrier/Macro/ContinuousInverse.lean) 是第 9 节对角主部系统的连续时间结论。假定 $a<b$，$c$ 光滑、正且空间周期，低阶矩阵 $B,C$ 光滑、空间周期，可取复值。则存在有界线性右逆，解

$$
u_t=\operatorname{diag}(c,-c) u_{xx}+Bu_x+Cu+f.
$$

对每个时间系数连续且 $\sum_i\|f_i\|_\infty<\infty$ 的输入，输出为同一周期下的傅里叶系数。端点值由解算子选取。各频率方程以区间积分等式给出。

## 编码与估计

令 $\rho_i=1+|m_i|$。连续路径空间的范数是各路径一致范数之和。输出 $Qf$ 的第 $i$ 项存储 $\rho_i^2 u_i$，[`raw 2`](../../Migration/Carrier/Macro/OrderCoordinates.lean) 取回 $u_i$。[空间矩阵](../../Migration/Carrier/Macro/SpatialAction.lean)定义有界映射 $L$，把这种加权输出送到未加权的空间微分项。因此时间导数是 $f+LQf$，空间二阶范数和时间导数范数都受输入范数控制。

## 如何排除全部障碍

[`continuous_trial`](../../Migration/Carrier/Macro/ContinuousTrial.lean) 证明试解产生的右端是 $(I-K)f$。如果有连续线性泛函在所有可解右端上消失，它就在 $I-K$ 的值域上消失。这给出[任意阶频率衰减](../TotalAdjoint/README.zh.md)。另一方面，[单频常数和原函数测试](../../Migration/Carrier/Macro/FreeTests.lean)给出伴随方程所需的两个条件。于是[具体系统的唯一性](../AdjointControl/README.zh.md)迫使该泛函为零。由[线性关系的右逆引理](../KernelApproximation/README.zh.md)得到精确解算子。

此结论针对连续时间输入。还需构造与时间 $L^1$ 估计兼容的选取。

## 接续证明

[对角主部下的共同右逆与式（9.1）](../InverseEstimates/README.zh.md)用两次余项作用构造共同右逆。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Macro.ContinuousInverseAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 368 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Macro/ContinuousInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Macro` 中 703 个声明，其中 518 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
