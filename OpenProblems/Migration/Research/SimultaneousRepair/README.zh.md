# 两种时间范数下同时消去误差

[`Joint.repair`](../../Migration/Carrier/Assembly/SimultaneousRepair.lean) 把[全频率近似右逆](../PhysicalParametrix/README.zh.md)升级为精确右逆，前提是具体方程满足下述条件。设 $P$ 是近似右逆，$\mathcal L$ 是待求逆的方程，记 $D=\mathcal L P$。

- $D$ 对右端线性，在两种时间范数下都满足 $\|Df-f\|\le\frac12\|f\|$。
- 连续输入视作可积输入后，两个 $D$ 的输出一致。

则 $P D^{-1}$ 精确解方程。速度、空间导数和由时间积分得到的位移最大值估计，常数均至多翻倍。

## 修正只作用在右端

[`Near.repair`](../../Migration/Carrier/Assembly/ForcingRepair.lean) 将加权绝对可和的傅里叶系数等距地写成 $\ell^1$ 序列。Lean 在这个完备空间中验证 $D$ 可逆。由

$$
\|f\|\le \|Df\|+\|Df-f\|\le \|Df\|+\tfrac12\|f\|
$$

得到精确的常数 $2$。`Repair.agree` 用逆的唯一性证明两个逆与时间空间的包含映射可交换。

## 给完整微分留下多少误差

`prepared` 给定任一固定系数上界 $M$，选择带宽 $\eta$ 和充分大的周期数 $n$，使主项误差加上下式不超过输入范数的一半。

$$
M\left(\eta C+\frac{C+L_\eta}{n}\right)\|f\|_{j,p}.
$$

这里 $C$ 控制水平位移，在选定 $\eta$ 前已确定。$L_\eta$ 控制微观位移，可以依赖 $\eta$。`near_of_small` 将这个余量与主项误差相加。具体的低阶系数仍须逐项验证。

## 接续证明

[对低阶扰动一致的精确右逆](../PerturbedInverse/README.zh.md)验证两个主项的线性与相容性，并明确低阶项需要满足的估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Assembly.SimultaneousRepairAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 566 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Assembly/SimultaneousRepairAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Assembly` 中 174 个声明，其中 93 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
