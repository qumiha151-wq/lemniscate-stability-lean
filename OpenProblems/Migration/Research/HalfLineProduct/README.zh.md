# 半直线上衰减的傅里叶级数

这里为简单初始曲线的两种周期问题构造一个公共函数空间。`Waves` 的每个频率是一条有界连续复路径 $u_n$，范数是 $\sum_n\|u_n\|_\infty$。实值函数由下面的级数给出
$$
   u(t,x)=\operatorname{Re}\sum_{n\in\mathbb Z}
     e^{-\max(t,0)/2-|n|}\,u_n(t)\,e^{inx}.
$$

[`view_jet` 与 `jet_bound`](../../Migration/Carrier/WaveFlow/DecayingSeries.lean) 证明对任意非负整数 $j$，这个级数可逐项取 $j$ 阶空间导数，所得导数联合连续，并且
$$
 |\partial_x^j u(t,x)|\le j!\,e^{-t/2}\|u\|,\qquad t\ge0 .
$$
空间周期为 $2\pi$。时间路径在本步只需要连续。

## 非线性乘积

[`view_times`](../../Migration/Carrier/WaveFlow/HalfLineProduct.lean) 给出连续实双线性算子 `times`，其重构恰好是两个实值函数的逐点乘积。证明先将第一个输入与其反射共轭取平均，再做带权卷积。这样对任意复系数都成立，无需附加共轭对称假设。

该空间提供非线性方程所需的乘法和衰减估计。时间演化方程还需另外求解。

## 接续证明

[时间方程的两个有界逆](../PathResolvers/README.zh.md)证明两种指数积分都定义连续线性算子，给出导数和范数估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.HalfLineProductAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 17 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/HalfLineProductAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 127 个声明，其中 107 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
