# 整体迁移对初始形状和长度惩罚的稳定性

[八页英文证明的 TeX 源码](MigrationOpen.tex) · [自由流结论](../../../Migration/Native/FreeOpenVerified.lean) · [正惩罚结论](../../Native/PenalizedOpenVerified.lean) · [核验记录](verification.json)

## 两个问题各有独立入口

给定一条直线，经过刚体运动可把它写成横轴。下文的迁移要求整条初始曲线严格在上半平面，随后在**同一个正时刻**所有点都严格在下半平面。允许自交。解在含初始时刻的闭区间上联合光滑，满足纯法向方程

$$
\partial_t X=(-k_{ss}-k^3/2+\lambda k)N.
$$

其中 $s$ 是弧长，$k$ 是有向曲率，$N=iT$。越线时刻在时间区间内部。初始值保留原参数。

取[已验证的参考曲线](../../../Migration/Migration/SeedFinal.lean) $\gamma_*$，参数周期 $2\pi$，参数速度 $8$。存在同一个 $\varepsilon>0$，使所有满足

$$
\max_{0\le j\le 4}\sup_x |y^{(j)}(x)-\gamma_*^{(j)}(x)|<\varepsilon
$$

的光滑周期映射 $y$ 都有以下性质。

* **自由流**下，$y$ 本身会整体迁移。无需缩放。见 `free_open`。
* **带长度惩罚的流**下，给定任意 $B\ge 0$，存在统一的 $s_B>0$，使每个 $0<c<s_B$ 和 $|\lambda|\le B$ 都使 $cy$ 整体迁移。尤其对每个正惩罚系数都成立。见 `penalized_open`。

邻域先于 $B$ 选定。尺度上界对邻域内全部曲线有效。这里的 $C^4$ 指接近程度，初始映射仍要求光滑。正则性、零转数都可推出。参数速度允许随位置改变。结论没有给出邻域半径、缩放阈值的数值或统一的物理越线时间。

## 为什么可以把计算限于一条曲线

取等弧长参数 $x$，令 $\rho=L/(2\pi)$、$dt/du=\rho^4$、$\mu=\lambda\rho^2$，用切角 $\theta$ 描述切向 $T=e^{i\theta}$。记 $v=\theta_x$，$w=\theta_{xx}$，$S=w^2-v^4/2+\mu v^2$。令 $\langle\cdot\rangle$ 表示周期平均，$\mathcal P S$ 是 $S-\langle S\rangle$ 的零均值周期原函数。

[一个全导数恒等式](../../PenalizedMigration/BasinBalance.lean)把含有切角三阶导数的速度写成

$$
\frac{X_u}{\rho}=(\mathcal P S)T+\tfrac12 v^3N+\partial_x\big[(\mu-v^2)T-wN\big].
$$

最后一项的平均为零。由此可先用切角及其前两阶导数得到弧长质心的速度，再对切向积分恢复全部位置。这和[切角方程的解算子](../../PenalizedMigration/ChargeSolution.lean)使用的范数吻合。整个参考时间区间上的解对初值连续依赖，初末两个严格符号在紧的参数圆上同时保持。把初始半径 $R$ 改为 $cR$ 后只需控制一个数 $\mu(0)=\lambda(cR)^2$。最后恢复物理时间和材料坐标。

## 不依赖具体例子的几何判据

设一条有周期实切角的等速闭曲线 $\gamma$ 已有一次严格自由迁移，满足英文证明第 2 节的角度演化条件。对任意光滑零转数闭浸入 $y$，取

$$
s_y(p)=\int_0^p |y'(z)|\,dz,\qquad
R=L_y/(2\pi),\qquad
J_y(x)=R^3 k_{ss,y}\big(s_y^{-1}(Rx)\big).
$$

令 $r=L_\gamma/(2\pi)$。存在 $\delta>0$，只要起点距离、$|R-r|$、起点单位切向距离和 $J_y-J_\gamma$ 的均方根都小于 $\delta$，且 $c>0$、$|\lambda|(cR)^2<\delta$，就有 $cy$ 整体迁移。固定起点并作保向重参数化不会改变这四项。取 $c=1,\lambda=0$ 就得到自由流。

关键是把切角差 $G$ 在起点选到最小分支，得到 $G'''=J_y-J_\gamma$。两次使用周期函数导数的零点，结合 Parseval 恒等式，就控制了切角差的带权傅里叶绝对和。再用紧性把通常的 $C^4$ 邻域放进这四项界内，过程中无需对弧长反函数反复求导。

| 证明步骤 | Lean 文件 |
| --- | --- |
| 任意满足条件的自由迁移参考解 | [BasinOpen](../../PenalizedMigration/BasinOpen.lean) |
| 质心与位置连续性 | [BasinCenter](../../PenalizedMigration/BasinCenter.lean) · [BasinRead](../../PenalizedMigration/BasinRead.lean) |
| 原弧长标签下的几何判据 | [BasinIntrinsic](../../PenalizedMigration/BasinIntrinsic.lean) |
| 小扰动的正则性和转数 | [BasinHomotopy](../../PenalizedMigration/BasinHomotopy.lean) |
| 原参数的 $C^4$ 邻域 | [BasinOrdinary](../../PenalizedMigration/BasinOrdinary.lean) |
| 代入同一轨道，两个结论共用同一个半径 | [BasinAnswer](../../PenalizedMigration/BasinAnswer.lean) |

## 验证范围与复算

[命名空间检查](../../PenalizedMigration/BasinAudit.lean)遍历 `Charge.Basin` 下的 248 条声明，包括辅助声明。只允许 `propext`、`Classical.choice`、`Quot.sound`。自由流和带惩罚流的两个具体结论各自使用**相同的** 908 次原生判定，来自原自由流的 454 段，依赖 Lean 原生求值路径。这里没有增加新的原生判定。完整实例的验证仍需要那条轨道。

在 `OpenProblems/PenalizedMigration` 目录可以只核验解析证明。项目固定使用 Lean 4.33.1。

```sh
lake build PenalizedMigration.ChargeAudit PenalizedMigration.BasinAudit
```

核验具体结论还需按[原轨道复算说明](../../../Migration/Native/README.zh.md)准备数据并生成 `MigrationVerified.olean`。使用同一源码和工具链。已有完整复算结果时可以直接执行下面的命令。自由流和正惩罚流可以分别运行。

```sh
lake env python Research/OpenMigration/check_open.py --free
lake env python Research/OpenMigration/check_open.py --penalized
```

[脚本](check_open.py)会重新编译所选入口，逐项核对两类判定和 000 至 453 的编号。它使用前一步生成的可信本地对象。日志保存在 `../Migration/Native/.replay/art/`。只编译解析库不会检查 454 段。

本次本机复核对 39 个已有模块和 35 个新模块使用空的项目输出目录，直接调用 Lean，并使用同版已编译的 Mathlib 及其余依赖。两个具体入口还连接到已核验的参考轨道。见[复核记录](verification.json)。
