# 中心微观方程只有两项误差

[`Center.identity`](../../Migration/Carrier/Center/CentralEquation.lean) 和 [`Center.residual`](../../Migration/Carrier/Center/CentralResidual.lean) 给出从周期单胞方程到长周期物理方程的精确恒等式和误差界。

设 $y_\tau=z$，$z+c\mathcal J_0 y=u$。令 $D$ 在慢频率上乘以[上一节的倒数权重](../SmoothingOrders/README.zh.md) $d_m=(1+|m|/R)^{-K}$，其中 $K\ge j+4$。用 $\mathcal F$ 表示相位零时限制到长周期曲线的操作。取 $Y=\mathcal F D y$，$Z=\mathcal F D z$。Lean 证明 $Y_\tau=Z$，并将物理残差分成两项，

$$
Z+c\mathcal J_{\rm phys}Y-\mathcal F D u
=\mathcal F(cD-Dc)\mathcal J_0y
 + c\mathcal F(\mathcal J_{\rm mov}-\mathcal J_0)D y .
$$

这里 $\mathcal J_{\rm mov}$ 在慢频率 $m$ 上使用相位 $m/N$。上式中 $c$ 在限制前按慢变量相乘，在限制后按物理变量相乘。

## 两项怎样变小

* [交换子](../../Migration/Carrier/Center/RateChange.lean)的界只用 $c$ 的第 $K$ 阶系数矩。在[一般形式](../../Migration/Carrier/Center/MultiplierChange.lean)中，每个乘子系数可以是巴拿赫空间之间的有界线性映射。
* [实际微分的误差](../../Migration/Carrier/Center/CentralPhase.lean)使用三阶快变量权重和 $K$ 阶慢变量权重，保留全部慢频率。

若 $c$ 的时间一致系数矩不超过 $C$，两项合计满足

$$
|Z+c\mathcal J_{\rm phys}Y-\mathcal F D u|_{j,p}
\le \eta\, P(K,j,C)\|y\|_{0,j+4;p}.
$$

$P$ 由已证明的换基常数和可和系数矩给出。这个结论从单胞方程出发，平移方向仍由宏观方程负责。

## 接续证明

[中心微观方程的共同近似右逆](../CenterInverse/README.zh.md)将误差估计接到实际的周期雅可比方程上。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Center.CentralResidualAudit`。本组 14 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 277 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Center/CentralResidualAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Center` 中 108 个声明，其中 86 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
