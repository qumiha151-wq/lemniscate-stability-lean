# 四阶项与低阶项的差值估计

把待修正的空间数据记为 $P=(z,z_2,z_3,z_4,g,\lambda)$，其中 $g$ 为切向参数速度，$\lambda$ 为长度惩罚系数。令 $a(z)=|z|^{-4}$，$\alpha$ 为固定的四阶主系数。分离线性主项后，空间余项为

$$
\mathcal R(P)=(a(z)-\alpha)z_4+
  \operatorname{nonlinear}(z,z_2,z_3)-gz-\lambda |z|^{-2}z_2 .
$$

[`nonlinear_difference`](../../Migration/Carrier/Corrector/NonlinearDifference.lean) 控制同一参考数据附近的两个输入。设前四个分量的扰动均不超过 $\delta$，参考主系数与 $\alpha$ 的差不超过 $\varepsilon$。若前三个分量的加权差不超过 $\rho$，四阶分量的加权差不超过 $\tau$，则

$$
\|W(\mathcal R(P)-\mathcal R(Q))\|
 \le (A\delta+\varepsilon)\tau+A(K+2)\rho.
$$

$K$ 控制参考数据和斜率的倒数。$\delta\le1$ 且 $K\delta\le1/2$。常数 $A$ 只按 $K$ 选择。第四阶的差乘以小系数，前三阶的差可利用[线性解算器的阻尼增益](../VariableInverse/README.zh.md)。

## 权重放在哪里

[`Tested`](../../Migration/Carrier/Corrector/WeightedDifferences.lean) 对两个函数分别取原范数，只对差值乘实权重 $W$。乘积法则中每一项只有一个差值，因此无需反复估计权重。倒数利用两端都可逆的恒等式。

[`fixed_prices`](../../Migration/Carrier/Corrector/CurvatureDifferences.lean) 在已有代数规则上同时验证四阶主系数、曲率三次项、切向项和长度项。取 $\lambda=0$ 即自由流。

## 接续证明

[零初值差的非线性修正](../UniformCorrection/README.zh.md)给出统一的小误差条件，解出修正并保持非零速度。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Corrector.NonlinearDifferenceAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 779 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Corrector/NonlinearDifferenceAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Corrector` 中 133 个声明，其中 61 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
