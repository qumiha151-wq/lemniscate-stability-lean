# 合并处理慢背景和局部扰动

[`Coupled.product`](../../Migration/Carrier/Wiener/CoupledProduct.lean) 使用一对实际函数 $(u_0,u_1)$，分别表示慢背景与叠加局部扰动后的总场。用 $|\cdot|_\infty$ 和 $|\cdot|_1$ 表示逐个傅里叶系数取时间范数、再作带权绝对求和。这里的 $n$ 是长周期中的单元数。

| 同时成立的上界 | 慢背景 $u_0$ 的上确界 | 总场 $u_1$ 的上确界 | 差 $u_1-u_0$ 的时间积分 |
|---|---|---|---|
| `Weak`，大小 $A$ | $A$ | $A$ | $nA$ |
| `Strong`，大小 $B$ | $B/n$ | $B$ | $B$ |

## 消去时间损失

弱估计适合水平斜率，强估计适合高阶空间导数和时间导数。设 $u$ 满足第一行、$v$ 满足第二行，把乘积差写成

$$
u_1v_1-u_0v_0=u_1(v_1-v_0)+v_0(u_1-u_0).
$$

右侧第一项的积分界为 $AB$，第二项为 $(B/n)(nA)$。因此逐项乘积满足大小 $2AB$ 的强估计，常数与 $n$ 无关。这个恒等式允许在一套估计内控制慢修正和局部修正。

## 从系数到函数

[`recover` 与 `unique`](../../Migration/Carrier/Wiener/WienerBounds.lean) 从长周期上的实际函数恢复系数。`Bound.times` 证明两种时间范数下的乘积不等式，[`Bound.mass_star`](../../Migration/Carrier/Wiener/WienerScalars.lean) 证明共轭换频保留时间积分范数。

这一步建立非线性估计使用的乘法规则，接续[几何方向导数右逆](../GeometricInverse/README.zh.md)。

## 接续证明

[慢背景与局部扰动的联合不动点](../CoupledSolve/README.zh.md)用三个系数序列构成闭子空间，证明一个实值方程组的不动点判据。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Wiener.CoupledProductAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 591 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Wiener/CoupledProductAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Wiener` 中 85 个声明，其中 67 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
