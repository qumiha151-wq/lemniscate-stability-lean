# 多项式非线性余项的统一界

[`Polynomial.secant_bound`](../../Migration/Carrier/Wiener/PolynomialEstimate.lean) 给出[法向多项式](../PolynomialDefect/README.zh.md)在两个取值之间的余项界。设 $\delta\le1$ 控制两点到基准的距离，$d$ 控制两点之差，$V$ 是沿差方向在基准处的导数。在 `Ready` 列出的十个输入满足统一界 $A$ 时，存在只依赖 $A$ 和固定表达式的 $B$，使

$$
F(P)-F(Q)-V
\quad\text{满足大小为 } B\delta d \text{ 的强估计。}
$$

常数统一适用于全部长周期、时间区间和权阶。输入界本身允许依赖固定的权阶。

## 哪些输入需要强估计

- 六个弱输入为基准标架坐标 $z_0$、它的倒数、固定归一化系数、载波曲率与切向量、当前标架坐标 $z$。
- 四个强输入为 $z_x,z_{xx},z_{xxx}$ 与时间速度。多项式的每个单项式都至少包含一个强输入。

[`Secant.product`](../../Migration/Carrier/Wiener/SecantAlgebra.lean) 通过乘积差的恒等式传递界。[`Rule.estimate`](../../Migration/Carrier/Wiener/UniformRules.lean) 对常数、加减乘法、共轭逐步证明统一性。`Polynomial.rule` 核实实际方程属于这个类别，无需求出高次展开的逐项系数。

当 $B\delta\le 1/2$，该界可用于[联合收缩判据](../CoupledSolve/README.zh.md)。具体应用还需核对十个输入的大小和导数的取值。

## 接续证明

[右逆输出的 24 个实分量](../PairedCoordinates/README.zh.md)验证 22 个强分量和两个水平斜率分量在物理函数上的联合估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Wiener.PolynomialEstimateAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 597 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Wiener/PolynomialEstimateAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Wiener` 中 343 个声明，其中 208 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
