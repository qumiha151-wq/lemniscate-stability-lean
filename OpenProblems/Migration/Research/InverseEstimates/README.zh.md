# 对角主部下的共同右逆与式（9.1）

[`Law.free_estimates`](../../Migration/Carrier/Macro/InverseEstimates.lean) 证明第 9 节对角主部系统的共同右逆估计。系数条件与[连续右逆](../ContinuousInverse/README.zh.md)相同。任意固定 $a<b$ 上，时间输入可以是连续路径，也可以是实际的 $L^1$ 等价类。空间使用带多项式权重的绝对傅里叶系数和。

[`Inverse.continuous_equation`、`integral_equation` 和 `common`](../../Migration/Carrier/Macro/InverseEquations.lean)分别给出两种输入下的原方程及它们的一致性。特别地，可积输入产生的 $u$ 有连续代表，时间导数按积分等式理解。对连续输入，两种选取得到同一条路径，时间导数在 $L^1$ 中也相同。

$$
\|u_t\|_{0,p}+\|u\|_{2,p}\le C\|f\|_{0,p}
\quad (p=1,\infty),\qquad
\|u\|_{0,\infty}\le C\|f\|_{0,1}.
$$

## 为什么只需要连续空间上的一次求逆

记 $P$ 为试解，$\mathcal L P=I-K$，$Q$ 是已构造的连续右逆。对两种时间输入统一取

$$
\mathcal R f=P(f+Kf)+Q K^2 f.
$$

[`twice_integral` 和 `twice_continuous`](../../Migration/Carrier/Macro/DoubleRemainder.lean)利用一次频率增益，再用一次允许损失一阶频率的跨空间估计，将 $K^2$ 映到连续路径空间。于是 $Q$ 的输入总是合法。[代回方程](../../Migration/Carrier/Macro/DefectCorrection.lean)时，$I-K^2$ 与 $K^2$ 相加恰好给出恒等算子。

[`Law.free_inverse`](../../Migration/Carrier/Macro/FreeInverse.lean)将各部分合并为有界线性映射。[范数读出](../../Migration/Carrier/Macro/OrderReadout.lean)证明存储时加入的两个频率权重与原空间二阶范数恰好相等。

本页结论的主部是 $\operatorname{diag}(c,-c)$。回到一般变化的主方向还需要验证基底变换与一、二阶导数的关系。

## 接续证明

[傅里叶积分方程与时空点值方程](../VectorReadout/README.zh.md)用绝对收敛级数还原时空导数以及端点的取值。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Macro.InverseEstimatesAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 380 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Macro/InverseEstimatesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Macro` 中 806 个声明，其中 587 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
