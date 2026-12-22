# 慢变量中一个输入频率的精确解

[`Rate.impulse`](../../Migration/Carrier/Evolution/ImpulseEquation.lean) 处理慢变量中的输入 $e^{ila}f(t)$，其中 $f$ 为连续复值函数。令 $K_m(t,s)$ 表示[时间核](../Propagator/README.zh.md)在慢变量中的第 $m$ 个傅里叶系数。对于任意指定的起点或终点 $b$，取

$$
z_m(t)=\int_b^t K_{m-l}(t,s)f(s)\,ds .
$$

在所有输出频率 $m$ 上逐点成立

$$
z_m(b)=0,\qquad
z'_m(t)=\mathbf{1}_{m=l}f(t)-
\nu\sum_k\widehat c_k(\sigma t)\,z_{m-k}(t).
$$

* [`triangle_deriv`](../../Migration/Carrier/Evolution/TimeTriangle.lean) 只要求被积函数及其对第一个时间参数的偏导连续。原输入 $f(s)$ 不需要可微。积分方向已包含在公式里。
* [核的时间方程](../../Migration/Carrier/Evolution/KernelODE.lean)包含精确的对角线取值。[卷积等式](../../Migration/Carrier/Evolution/KernelProduct.lean)保留原来的变系数。
* [`response_deriv`](../../Migration/Carrier/Evolution/Duhamel.lean) 给出输入项与核的导数项。用[紧时间段上的统一界](../../Migration/Carrier/Evolution/TimeInterchange.lean)交换积分与卷积求和。

这一步允许任意实数 $\nu$，包括零。与时间长度无关的有界性还需要按 $\nu$ 的符号选择积分方向。推广到任意多个输入频率还需要估计求和。

## 接续证明

[单个频率的时间估计与四阶增益](../FourthGain/README.zh.md)用同一标量方程处理正、负特征值。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Evolution.ImpulseEquationAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 111 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Evolution/ImpulseEquationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Evolution` 中 117 个声明，其中 86 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
