# 雅可比场就是平面相似变换的法向分量

设 $\gamma=(X,Y)$ 是[周期平稳波](../StationaryWave/README.zh.md)，$T=(T_x,T_y)$ 为单位切向量，$N=(-T_y,T_x)$ 为单位法向量。曲率和切向量的周期是 $2\pi$，曲线每周期向右平移 $d>0$。

[`null_iff`](../../Migration/Carrier/JacobiKernel.lean) 和 [`parameters`](../../Migration/Carrier/PeriodicKernel.lean) 给出所有实值解的唯一表示

$$
 Jv=0\quad\Longleftrightarrow\quad
 v=N\cdot\big((U,V)+A\gamma+B(-Y,X)\big).
$$

这里 $J$ 是[周期二次型](../CellIndex/README.zh.md)中的四阶算子。四个常数分别对应两种平移、伸缩和旋转。结论适用于整个实轴上的经典解，无需先要求有界或周期。

## 从四阶方程降到逐次积分

记应力常数为 $C$，曲率为 $k$，$p=k'$，$R=f/(2C^2)$。把方程 $Jv=f$ 改写为

$$
 a'=-pR,\qquad b'=k^2R,\qquad
 (x,y)'=(a+kR)T+bN,\qquad v=N\cdot(x,y).
$$

先由[线性化应力](../../Migration/Carrier/JacobiStress.lean)读出伸缩量和旋转量，再[恢复切向分量](../../Migration/Carrier/TangentialRecovery.lean)，得到[正向推导](../../Migration/Carrier/JacobiChart.lean)。反过来，连续的 $f$ 已足以[恢复四阶导数](../../Migration/Carrier/ChartRows.lean)并[证明等价性](../../Migration/Carrier/JacobiRecovery.lean)。公式只除以正常数，穿过拐点也有效。

## 周期及复乘子

$f=0$ 时前两个量是常数，积分立即给出上述分类。平移一个周期后，法向分量的增量恰为 $d\, N\cdot(A,B)$。因此周期解只有两个平移方向。增量本身是周期函数，于是二阶差分恒为零。

对实部和虚部都解齐次方程的复值函数 $F$，若 $F(s+2\pi)=\mu F(s)$，二阶差分给出 $(\mu-1)^2 F(s)=0$。[`floquet`](../../Migration/Carrier/PeriodicKernel.lean) 因此排除零谱参数下所有 $\mu\ne1$ 的非零解。

## 接续证明

[周期逆算子与平均矩阵](../PeriodicInverse/README.zh.md)由两次积分构造正交解，并证明解的存在、唯一性与正则性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.JacobiModesAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 22 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/JacobiModesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier` 中 346 个声明，其中 274 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
