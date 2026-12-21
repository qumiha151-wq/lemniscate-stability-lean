# 式 (7) 左边三个线性方程的共同右逆

[`Motion.equation_seven_linear`](../../LengthGrowth/TwoEnds/EquationSevenLinear.lean) 给出两个移动端点和初始闭合条件同时存在时的线性解。对于 $R$ 足够大、两侧初始长度 $l,m\in[R/2,2R]$，常数与 $l,m$ 和整数转数 $n$ 无关。

令 $g$ 为曲率方程的受迫项，$h$ 为两项初始读数，$b=(b_+,b_-)$ 为两条长度方程的额外输入。用 $u$ 表示曲率扰动，$a_\pm$ 表示长度修正。[`LinearSolve`](../../LengthGrowth/TwoEnds/TriangularSolve.lean) 求解

$$
\mathcal L u=g,\qquad
D\mathcal C(K_0)u(0)=h,\qquad
a_\pm'=\Gamma_\pm u+b_\pm,\qquad a_\pm(0)=0.
$$

## 解与界

先用[式 (6)](../EquationSix/README.zh.md)解前两个方程。再代入[速度泛函](../EndpointVelocity/README.zh.md)，从零初值[积分](../EndDisplacement/README.zh.md)。数据空间取三个输入范数的最大值，记为 $D$。$g$ 使用 $e^{\eta t}$ 权重，$b_\pm$ 使用 $e^{\eta t/2}$ 权重。

$$
\|u\|_X\le C D,\qquad
\max_\pm\|e^{\eta t/2}a_\pm'\|_{L^2_t}\le C\sqrt R\,D.
$$

[整体范数界](../../LengthGrowth/TwoEnds/LinearOutputs.lean)为 $C\sqrt R$，也给出手稿所需的 $CR$ 上界。[曲率轨道](../../LengthGrowth/TwoEnds/FieldSolution.lean)在每个非负时刻满足低阶拼接条件。[实际位移](../../LengthGrowth/TwoEnds/RateSolution.lean)局部绝对连续，满足解除权重后的微分方程，且有有限极限。

[`all_turns_system`](../../LengthGrowth/TwoEnds/EquationSevenLinear.lean) 对已验证的轮廓给出 $\eta,L,C$，同时适用于 $R\ge L$ 和 $|n\pi|\le R$。这里处理式 (7) 左边的线性系统。右边的非线性项还需纳入不动点论证。

## 接续证明

[非线性初始闭合](../NonlinearReadings/README.zh.md)求解式 (7) 第三个方程。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.LinearSystemAudit`。本组 7 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 978 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/LinearSystemAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 2196 个声明，其中 1534 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
