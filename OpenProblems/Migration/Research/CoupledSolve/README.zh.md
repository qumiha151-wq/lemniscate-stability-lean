# 慢背景与局部扰动的联合不动点

[`real_equation`](../../Migration/Carrier/Wiener/CoupledSolve.lean) 将两个实值方程放在一个完备空间里求解。输入是一对允许复数值的右端 $P=(P_0,P_1)$，取[强估计](../CoupledProduct/README.zh.md)定义的半径为 $A$ 的闭球。记待消去的实值误差为 $F$。若

- $F(0)$ 的大小至多为 $A/2$；
- 对球内任意 $P,Q$，差 $F(P)-F(Q)-\operatorname{Re}(P-Q)$ 的大小至多为 $P-Q$ 大小的一半，

则球内存在实值 $P$ 满足 $F(P)=0$。这一步仅要求误差差值的估计。应用到具体方程时须另行核实两个条件。

## 完备性和实值性

[`Triple.closed`](../../Migration/Carrier/Wiener/CompleteData.lean) 将系数编码为三份加权绝对可和的数据，分别是 $nP_0$、$P_1$ 和 $P_1-P_0$ 在时间 $L^1$ 中的像。第三项由前两项决定，且这个条件在极限下保持。`Triple.Valid.strong`、`Triple.Valid.bound` 和 `Triple.onto` 验证乘积空间的最大范数与原三项估计等价，并覆盖所有满足强估计的函数对。

在这个闭子空间上取映射 $P\mapsto\operatorname{Re}P-F(P)$。`fixed_point` 应用压缩映射定理。映射的值为实数，因此不动点也是实数，代回即得两个误差同时为零。

## 接续证明

[与原误差同一阶的多项式方程](../PolynomialDefect/README.zh.md)把实际法向误差换为有限多项式，并保留基准点的值和全部一阶变化。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Wiener.CoupledSolveAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 593 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Wiener/CoupledSolveAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Wiener` 中 126 个声明，其中 99 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
