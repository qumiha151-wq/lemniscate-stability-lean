# 式（4.6）在任意阶快时间导数下的估计

[`Patch.Interior.all_orders`](../../Migration/Carrier/WaveFlow/AllTimeOrders.lean) 补上[基本误差界](../IntegratedMass/README.zh.md)的全部时间导数版本。使用[内部波列定理](../InteriorPulse/README.zh.md)构造的同一组波形。若 $|\lambda|\le\varepsilon/2$、$n\ge2$、$q\in K$，以 $r=n^2t$ 为时间变量，则两个物理误差都在闭半轴 $r\le0$ 上光滑。

对任意非负整数 $j$ 存在 $C_j>0$，使
$$
 \begin{aligned}
 |\partial_r^j E_p(r/n^2,q)|&\le C_j|\lambda|n^{-1}e^{r/2},\\
 |\partial_r^j P_p(r/n^2,q)|&\le C_j|\lambda|n^{-2}e^{r/2}.
 \end{aligned}
$$
这里导数作用于以 $r$ 为自变量的整个复合函数。振幅区间与阶数无关，$r=0$ 取左导数。

## 两种时间缩放

[`Patch.physical_closed_time` 和 `fast_height_eq`](../../Migration/Carrier/WaveFlow/PhysicalEndpoint.lean) 用时间导数的左极限补上切换点。物理高度误差始终等于归一化高度残差乘以 $n\sin q$。

`rescaled_primitive` 用有限区间上的微积分基本定理处理从负无穷开始的积分。`Positive.fast_mass_deriv` 证明
$$
 \frac{d}{dr}P_p(r/n^2,q)=-\sin^2 q\,R_V(r,q,nq).
$$
积分的上限提供 $n^{-2}$，刚好抵消密度时间导数中的 $n^2$。零阶密度估计用绝对收敛的积分，从一阶起用[归一化残差估计](../TimeBootstrap/README.zh.md)。

这些结论适用于远离转弯的内部波形，后续还需处理转弯区域和全局非线性修正。

## 接续证明

[对称振幅与正的三阶平均增益](../CubicMean/README.zh.md)验证两次反射保留偶数波列及三阶平均值的正性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.AllTimeOrdersAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 62 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/AllTimeOrdersAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 1486 个声明，其中 1105 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
