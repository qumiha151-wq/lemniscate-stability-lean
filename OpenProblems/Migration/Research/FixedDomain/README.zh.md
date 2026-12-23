# 厚度与频率无关的公共定义域

[`closed_space` 和 `closed_symmetry`](../../Migration/Carrier/MovingDensity/FixedDomain.lean) 将第 2 节和第 3 节的固定参数方程放在两个固定的复 Banach 空间之间。

未知量取八个有界连续场
$$
 y,\quad z,\quad z_q,\quad b,\quad b_q,\quad r,\quad I,\quad I_q .
$$
保留 $y'=z$、$z'=z_q$、$b'=b_q$、$I'=I_q$ 以及 $b(q)=b(0)+\sin q\,r(q)$。所有分量为 $2\pi$ 周期，按 $q\mapsto\pi-q$ 反射，$z,b_q,I$ 为奇，其余为偶。数据空间有三个分量 $G,J,P$，分别为偶、奇、偶。

## 取极限的步骤

每个点的周期、反射和商恒等式由连续的取值映射保留。导数关系则使用函数与导数同时一致收敛的定理。因此两个空间都在各自的乘积空间中闭合。商作为连续分量保留，转弯点不用除以 $\sin q$。

这些约束均不含 $d$ 或 $\omega$，所以改变参数时可以在同一对空间上讨论逆映射。

## 接续证明

[只含四个标量系数的算子](../ParameterOperator/README.zh.md)把三行方程写成固定有界算子的组合，并验证可逆点的参数正则性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingDensity.FixedDomainAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 26 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingDensity/FixedDomainAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingDensity` 中 152 个声明，其中 70 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
