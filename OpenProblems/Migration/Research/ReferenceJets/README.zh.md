# 长周期参考曲线的导数误差

给定光滑正则的慢曲线 $\gamma$ 和满足 [`Forward`](../UniformGauge/README.zh.md) 的单周期运动 $Z$。沿 $(t,x/N,x)$ 观察双周期波纹 $r$，取参考曲线

$$
X_N(t,x)=N b\,\gamma(x/N)+r(t,x/N,x).
$$

这里 $b$ 是每周期平均位移。`reference_closed` 证明长周期闭合，`reference_zero` 把已构造的末态主项精确写成 $X_N(0)+U$，保留位置修正 $U$。

## 为什么求导后误差仍小

[`Approximates.derivative`](../../Migration/Carrier/Comparison/UniformRemainders.lean) 利用链式法则。沿观察路径求导等于 $\partial_x+N^{-1}\partial_y$，每多出一次慢变量导数就带来一个 $N^{-1}$。余项的加权傅里叶范数在固定时间段的所有子区间上一致有界。这给出任意固定阶的空间估计。

[`reference_higher`、`reference_immersed` 和 `jet_error`](../../Migration/Carrier/Comparison/ReferenceJets.lean) 分别证明各阶导数逼近、充分大周期下的统一正速度下界，以及四个空间导数和时间导数相对冻结数据的共同 $C_j/N$ 上界。时间导数与冻结数据精确相同。

这些结论控制代入方程的输入。比较实际流还需要控制方程误差并解出修正。

## 接续证明

[傅里叶误差的四则运算](../TrackingAlgebra/README.zh.md)证明小扰动下的倒数估计和物理函数的不动点原理。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Comparison.ReferenceJetsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 756 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Comparison/ReferenceJetsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Comparison` 中 183 个声明，其中 129 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
