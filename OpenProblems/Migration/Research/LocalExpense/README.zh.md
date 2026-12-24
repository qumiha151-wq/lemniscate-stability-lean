# 初值、截断边缘和末时刻的误差

记 `r` 为相对高度，`E` 为带截断的相对高度能量，`J` 为局部长度。只在 `u>3/4` 的区域比较。以下估计使用[局部截断](../LocalHeightWeight/README.zh.md)。

## 初始精度和演化期间的要求不同

[`Test.start`](../../Migration/Carrier/RelativeGraph/LocalExpense.lean)证明，若初始时 `r²+rₛ²≤H₀`，则 `E(0)≤8H₀J(0)`。

[`Test.coarse`](../../Migration/Carrier/RelativeGraph/LocalExpense.lean)表明，之后只需一个粗界 `|r|≤B`，即可取 `H=B²+4` 控制 `r²+rₛ²`。关键是 `rₛ` 使用弧长导数，因而倾斜甚至折返的实际曲线也满足所需的界。

## 边缘项的显式系数

用 `l` 表示法向力代价的空间积分，`m` 表示截断支集内的曲率尺度，记 `C=cost(128m,l)`。[`Test.inequality`](../../Migration/Carrier/RelativeGraph/LocalExpense.lean)给出

`E′ ≤ 2CE + δ¹⁷⁶((16(H+2)J+128P)(1+C)+Hl)`。

[`Test.final`](../../Migration/Carrier/RelativeGraph/LocalExpense.lean)在末时刻 `u=1` 处给出 `r²≤8E+16δ¹⁷⁶HJ`。这两个结论都要求 `P<1/64`。控制随时间变化的 `P,J,m,l` 后，才能由这组公式得到最终的数值尺度。

## 接续证明

[从初始局部误差控制末时刻高度](../DiskComparison/README.zh.md)只用初始局部数据和参照图像，得到任意末时刻点的高度误差界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.RelativeGraph.LocalExpenseAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 51 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/RelativeGraph/LocalExpenseAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.RelativeGraph` 中 500 个声明，其中 331 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
