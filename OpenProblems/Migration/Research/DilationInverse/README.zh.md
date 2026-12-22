# 从宏观时间回到物理时间

[`Dilation.uniform`](../../Migration/Carrier/PhaseLinear/DilationInverse.lean) 说明，对于给定宏观右逆，同一个常数适用于所有正比例的时间换算 $t=\sigma\tau$。闭区间两端对应。这里不要求 $\sigma$ 有正的一致下界。

记 $P(t)$ 为空间二阶算子。把右端 $f(\tau)$ 改写成 $f(t/\sigma)$，应用宏观右逆，再把输出拉回物理时间，记为 $W$。真正的位移是 $U=W/\sigma$。令 $Z$ 是物理时间速度，则[逐个傅里叶系数的方程](../../Migration/Carrier/PhaseLinear/SlowedEquation.lean)为

$$
U_\tau=Z,\qquad Z=f+P(\sigma\tau)W.
$$

对于 $p=1,\infty$，有

$$
\|Z\|_{0,p}+\|W\|_{2,p}\le K\|f\|_{0,p},
\qquad \|U\|_{0,\infty}\le K\|f\|_{0,1}.
$$

## 两种抵消

[`TimeDilation`](../../Migration/Carrier/PhaseLinear/TimeDilation.lean) 证明连续路径拉回后的一致范数不变，时间积分范数乘以 $\sigma^{-1}$。同一换算公式适用于可积等价类及其不定积分。[`DilationOrders`](../../Migration/Carrier/PhaseLinear/DilationOrders.lean) 把公式推广到任意空间权重。

在[二阶估计](../../Migration/Carrier/PhaseLinear/SlowedBounds.lean)中，输入与输出的时间换算因子互相抵消。在[位移上界](../../Migration/Carrier/PhaseLinear/SlowedPoint.lean)中，输入积分范数带来的 $\sigma$ 抵消把 $W$ 还原成 $U$ 需要的 $\sigma^{-1}$。[`agrees`](../../Migration/Carrier/PhaseLinear/SlowedTrace.lean) 说明同一连续输入下位移和速度的两种选取一致。

本组对任意具备第 9 节右逆的系统成立。代入 $\sigma=\kappa/n^2$ 后，$W$ 的二阶导数还需按长周期空间变量换算。

## 接续证明

[宏观右逆与实际法向主项](../TranslationSource/README.zh.md)把空间导数和时间导数的比例代入法向方程，完整还原平移主项。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.PhaseLinear.DilationInverseAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 423 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/PhaseLinear/DilationInverseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.PhaseLinear` 中 118 个声明，其中 91 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
