# 指定投影的长时间轨道与式（12.8）

[`realized_profile`](../../Migration/Carrier/Terminal/RealizedProfile.lean) 从一条在 $[A,0]$ 上简单、满足相位律的周期曲线 $Y$ 出发。要求 $A<0$，且 $Y$ 在稍大的闭区间上光滑、正则。给定这些条件后，可以选定统一常数，使每个充分小的正投影 $d$ 都有下列性质。

- [`Branch.Matches`](../../Migration/Carrier/Departure/ExactProjection.lean) 使单周期末态沿负特征方向的投影精确等于 $d$，并给出严格的宽度和能量条件。
- 对所有充分大的周期数 $N$，[`Detailed`](../../Migration/Carrier/Terminal/DetailedMotion.lean) 给出同一对闭曲线。在开时间区间内，两条曲线都满足原始自由流法向方程。离开轨道有[统一弦长下界](../EmbeddedRelease/README.zh.md)，在任意固定的内部慢时间，归一化曲线的长度趋于对应相位长度除以 $b$。
- 在时间端点 $0$，令 $Z^d$ 为单周期末态，$P^d(x)=Z^d(x)-bx-c_0$，其中 $c_0$ 是背景波扣除线性部分后的均值。`part_eq` 保留这个固定偏移。`Resolved.terminal` 给出

$$
X_N(x,0)=NbY(0,x/N)+\partial_aY(0,x/N)P^d(x)+U_N(x,0)+E_N(x).
$$

这里 $b$ 是背景波的平均水平速度。$U_N$ 一致有界，$\partial_x U_N$ 和 $E_N$ 的零阶至六阶空间导数都满足 $G/N$ 的上界。一般形式 [`projected_sequence`](../../Migration/Carrier/Terminal/RealizedProfile.lean) 允许预先指定任意固定阶。

这完成了式（12.8）和此前的长时间轨道构造。还需构造所要求的相位，并验证同一条轨道在终点后的延拓和比较。

## 接续证明

[把法向方程写成向量方程](../UniformGauge/README.zh.md)引入切向参数速度，证明冻结后的完整向量方程和速度下界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Terminal.RealizedProfileAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 751 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Terminal/RealizedProfileAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Terminal` 中 111 个声明，其中 78 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
