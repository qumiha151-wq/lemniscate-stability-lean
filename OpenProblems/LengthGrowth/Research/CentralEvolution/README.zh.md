# 整线中心的加权右逆

[`central_solver`](../../LengthGrowth/TwoEnds/CentralSolver.lean) 给出[一般转数构造第 2 节](../RotatingFront/AllTurning.md)的整线中心解算子，并在同一权重下给出两个平坦端各自使用的零初值解算子。对任意 $\varepsilon>0$，可取 $0<\eta<\min(\varepsilon,1/8)$。中心的初值自由。

## 整线结论

记 $A=D\mathcal B(U)$，$g=e^{\eta\tau}f$ 为任意实值平方可积输入，空间变量在整条实线上，时间变量为正。[`LineInverse`](../../LengthGrowth/TwoEnds/LineInverse.lean) 的有界实线性映射输出 $p=e^{\eta\tau}u$ 的零至四阶空间导数和 $q=e^{\eta\tau}u_\tau$，时间迹由另一族有界实线性映射给出。它们满足

$$
q=g+Ap,\qquad p_\tau=q+\eta p,
$$

$$
\|p\|_{L^2_\tau H^4_x}+\|q\|_{L^2_\tau L^2_x}
 +\sup_{\tau\ge0}\|p(\tau)\|_{H^2_x}
 \le C\|g\|_{L^2_\tau L^2_x}.
$$

Lean 对有限列使用最大范数，等价于通常的各阶范数之和。构造中的时间原函数延拓到整条时间轴，估计限制到正时间后仍然成立。`LineInverse.physical_estimate` 直接写出去权解与原权函数的范数关系。

## 证明入口

| 环节 | 核对内容 |
| --- | --- |
| [分解输入](../../LengthGrowth/TwoEnds/RealSectors.lean) | 对左右任意实值输入取半差和半和，合并后恢复原输入。 |
| [整线空间算子](../../LengthGrowth/TwoEnds/IntrinsicOperator.lean) | 从整线导数恢复两侧数据，使用[已验证的方向导数](../WholeLineDomain/README.zh.md)。 |
| [受迫方程](../../LengthGrowth/TwoEnds/WholeForcing.lean) | 对给定整线输入验证 $q=g+Ap$ 及实值性。 |
| [时间迹](../../LengthGrowth/TwoEnds/AllTimeTrace.lean) | 在每个时刻拼接低阶导数，连续性和[统一界](../../LengthGrowth/TwoEnds/WholeEstimate.lean)覆盖初始时刻。 |
| [时间积分](../../LengthGrowth/TwoEnds/WholeTimeLaw.lean) | 任意两时刻的差等于 $q+\eta p$ 的积分。[移除权重](../../LengthGrowth/TwoEnds/RemoveTimeWeight.lean)后得到弱方程 $u_\tau=f+Au$。 |

本结果解决整线中心与平坦端各自的线性问题。[长度不同的双端](../CoupledWindows/README.zh.md)已经完成截断误差的联合校正。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.CentralEvolutionAudit`。本组 15 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 371 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/CentralEvolutionAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 518 个声明，其中 397 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
