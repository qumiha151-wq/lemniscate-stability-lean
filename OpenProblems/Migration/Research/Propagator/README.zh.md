# 统一的时间核与傅里叶衰减

第 9 节的标量核和式 (10.8) 都需要同一种估计。设 $c(t,a)$ 光滑、对 $a$ 为 $2\pi$ 周期，且在 $[A,B]$ 上 $c\ge 2d>0$。对任意时钟速率 $\sigma$ 和实参数 $\nu$，令

$$
P(t,s,a)=\exp\left(-\nu\int_s^t c(\sigma u,a)\,du\right),\qquad r=\nu(t-s).
$$

若 $\sigma s,\sigma t\in[A,B]$ 且 $r\ge 0$，[`Rate.decay`](../../Migration/Carrier/Evolution/KernelDecay.lean) 给出对每个自然数 $k$ 一致成立的估计

$$
(1+|m|)^k
\left(|\widehat P_m|+|\widehat{c(\sigma t,\cdot)P}_m|\right)
\le C_k(1+|m|)^{-2}e^{-dr}.
$$

因此正向和反向的积分可以用同一个可求和上界。常数在选取慢时钟、特征值、时间和频率之前确定。[`Rate.kernel_deriv`](../../Migration/Carrier/Evolution/Propagator.lean) 还给出 $\partial_tP=-\nu c(\sigma t,a)P$。

## 用紧区间代替逐阶计算

令 $b$ 是 $c$ 在慢时间两端点之间的平均值。[固定积分区间](../../Migration/Carrier/Evolution/RateSegment.lean)使这个定义在两端点重合时仍光滑。取 $q=(1+r)^{-1}$，$G(z)=e^{-1/z}$ 对 $z>0$ 成立，且在 $z\le0$ 取零。由 $b\ge 2d$，

$$
e^{-rb}=e^{-dr}e^{b-d}G\left(\frac q{b-d}\right).
$$

[光滑倒数延拓](../../Migration/Carrier/Evolution/PositiveCut.lean)保证右侧去掉 $e^{-dr}$ 后是[紧参数集](../../Migration/Carrier/Evolution/CompactKernel.lean)上的光滑函数族，包括 $q=0$。对这个函数族和它乘以终点系数后的函数族，分别应用[统一傅里叶估计](../../Migration/Carrier/Evolution/UniformMoments.lean)即可。

本组证明核及其估计。时间积分给出的解、两种时间范数和四阶增益另行验证。

## 接续证明

[单个慢频率的精确积分解](../ImpulseEquation/README.zh.md)证明卷积方程和正确的对角线项。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Evolution.PropagatorAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 28 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Evolution/PropagatorAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Evolution` 中 86 个声明，其中 57 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
