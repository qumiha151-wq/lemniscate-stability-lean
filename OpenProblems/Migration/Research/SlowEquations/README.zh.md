# 变振幅相位波的一阶修正方程

[`Slow.local_solution`](../../Migration/Carrier/WaveFlow/SlowEquations.lean) 在衰减路径空间内给出一个解析解算子。输入趋于零时，输出为零，且在固定小球上满足线性范数上界。这里处理的是[手稿](../Simple/Simple.tex)式 (4.3) 的一阶方程组。

## 九个输入

记快导数为下标 $x$，令 $D=(1+V)/(1+P_x^2)$。在 $s=\sin q$ 远离零的区域，令 $\beta=\cos q/s$。按 [`fields`](../../Migration/Carrier/WaveFlow/SlowSolver.lean) 的顺序，输入为

| 编号 | 含义 |
| --- | --- |
| 0–3 | $p=P_x,\ q_2=P_{xx},\ D-1,\ w=V_x$ |
| 4–5 | $e=\beta P+P_q,\ m=e_x$ |
| 6 | $R=2\beta Bp$ |
| 7 | $S=(1+V)(2\beta B+B_q)$ |
| 8 | $K=2\beta J+J_q$，其中 $J=(1+V)B_x$ |

解算子允许这九个输入先独立变化。实际使用时再代入周期解及其慢导数。

## 解算子验证的等式

令 $U$ 为高度修正除以 $s$，$W$ 为密度修正，$d$ 为比例系数的变化。写 $p_1=U_x+e$。`Solves.ratio` 与 `Solves.vertical` 证明
$$
 d(1+p^2)+2Dpp_1=W,\qquad
 U_r+D^2(U_{xx}+2m)+2Ddq_2-R=0 .
$$
`Solves.current` 与 `dv_r` 证明
$$
\begin{aligned}
 J_1 &= D^2 W_x+2Ddw-6D^2dpq_2
       -2D^3[p_1 q_2+p(U_{xx}+m)]+S,\\
 W_r &= (J_1)_x+K .
\end{aligned}
$$

求解时将 $d-W$ 作为第三个未知量。在零输入处，三条方程右端同时变成零，因而可用一个解析隐函数定理。`trace` 给出 $U(0,x)$ 与 $x$ 无关，`decay` 给出任意阶空间导数的指数衰减。以上是小输入下的解算子结论。慢变量的具体代入和剩余高阶项还需核对。

## 接续证明

[缓变振幅下的一阶修正和混合导数](../PatchBounds/README.zh.md)代入实际慢变振幅，在整个紧集上得到统一衰减估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.SlowEquationsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 38 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/SlowEquationsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 743 个声明，其中 585 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
