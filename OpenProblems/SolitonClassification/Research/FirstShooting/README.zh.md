# 第一个反射条件

[主定理 first_shooting](../../SolitonClassification/Reflection/GraphConvergence.lean)对应[高应力文稿](../HighStress/EllipticLimits.tex)第 5 节第四部分中 $x=0$ 的求解。对任意 $0<a<1$，在 $a$ 的同一邻域内，所有充分大的整数 $j$ 都有光滑的 $H_j(t)>0$，使真实方程的解在相位 $jP/2$ 处精确满足 $x=0$。

## 同时得到的极限

记 $D=\sqrt{3\gamma}$，$\omega=D/3$，$N_j=jP/2$，$\varepsilon_j=H_j/N_j$。以归一化相位 $s\in[0,1]$ 作自变量，从 $(x,y,w,\psi,J)=(0,-Dt,1,0,0)$ 出发。第五个变量 $J$ 是修正复平方的二阶虚部漂移的积分。它的右端在 $\varepsilon=0$ 仍有定义。

| 量 | 极限 |
| --- | --- |
| $H_j$ | $\pi(1+t^2)/(4\omega)$ |
| 端点 $(x,y,w,\psi)$ | $(0,-D/t,t^2,\pi/2)$ |
| 端点 $J$ | $\pi A(t)\mathscr Q(A(t)^2)/(2\omega t)$，其中 $A(t)=D(1-t^2)/(2t)$ |

每一项在较小的固定闭区间上连同一阶参数导数一致收敛。最后一行用到了[四分之一周期积分](../../SolitonClassification/Limits/QuarterDrift.lean)的显式值。

## 证明

- [统一方程组](../../SolitonClassification/Reflection/AugmentedField.lean)同时演化四个慢变量和 $J$。取值和取平均给出[两套方程](../../SolitonClassification/Reflection/SampleField.lean)。利用已有周期原函数的导数平均为零，可以直接读出[平均向量场](../../SolitonClassification/Reflection/SlowMeans.lean)。
- [时间换算](../../SolitonClassification/Reflection/EllipseClock.lean)给出显式平均轨道的参数。其导数是 $(\cos^2\xi+t^2\sin^2\xi)/\omega$，严格为正。用[反函数](../../SolitonClassification/Reflection/EllipseParameter.lean)验证[全部五个微分方程](../../SolitonClassification/Reflection/AveragedIntegral.lean)。
- 在[四分之一周期](../../SolitonClassification/Reflection/QuarterEndpoint.lean)，端点 $x$ 对 $H$ 的偏导为 $-2A(t)\omega/t^3<0$。[光滑平均](../SmoothAveraging/README.zh.md)与[统一求根](../SmoothShooting/README.zh.md)给出[精确的反射弧族](../../SolitonClassification/Reflection/ReflectionPieces.lean)。

[第二个端点条件](../TurnSelection/README.zh.md)进一步求出精确端点角，并证明同一转角的两支弧段存在。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Reflection.FirstShootingAudit`。本组 20 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 856 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Reflection/FirstShootingAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Reflection` 中 245 个声明，其中 184 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
