# 任意整数转数的闭曲线与同一长度增长率

[`Motion.driven_all_turns`](../../LengthGrowth/TwoEnds/DrivenGrowth.lean) 不带剖面存在性假设。它给出一个 $c>0$，对每个 $j\in\mathbb Z$ 都存在平面闭浸入，满足

$$
 \frac{L(t)}{t^{1/4}\log t}\longrightarrow c,\qquad
 \theta(t,z+4)-\theta(t,z)=2j\pi.
$$

[`DrivenLoop`](../../LengthGrowth/TwoEnds/DrivenLoop.lean) 记录每个物理时刻 $t\ge0$ 的空间光滑性、正速度、曲率和完整速度。这里的参数允许切向速度 $A$，法向速度为 $-(k_{ss}+k^3/2)$。去除 $A$ 和证明时空联合光滑需要后续步骤。

## 如何保留非零转数

在[实际解的固定反射轴](../EvolutionAxis/README.zh.md)下，将单位弧段沿轴反射并反向。以 $z/2$ 作展开坐标，[一个周期](../../LengthGrowth/TwoEnds/DoubleCell.lean)对应 $0\le z\le4$。先从切角减去 $j\pi u$，余项在单位区间两端为零。对余项作奇延拓，再加回 $j\pi z/2$。这样[切角的增量](../../LengthGrowth/TwoEnds/DoubleAngle.lean)精确等于 $2j\pi$。

[反射求导](../../LengthGrowth/TwoEnds/DoubleDerivative.lean)使奇偶性每次交换。由[曲率的所有阶导数](../../LengthGrowth/TwoEnds/DoubleJet.lean)得到[位置和切向](../../LengthGrowth/TwoEnds/DoubleArc.lean)在每个接缝处光滑。反射保留归一化方程的[完整速度](../../LengthGrowth/TwoEnds/DoubleVelocity.lean)。

## 物理时间与长度

[物理曲线](../../LengthGrowth/TwoEnds/PhysicalDouble.lean)从归一化时间 $1$ 启动，取 $\tau=\log(e^2+2t)/2$，$\rho=e^{\tau/2}$。物理长度等于 $2\rho\,d(\tau)$。两端位移都有极限，故 $d(\tau)/2-\omega\tau$ 有有限极限。由此 $c=2\cdot 2^{1/4}\omega$，其中 $\omega$ 来自同一个已验证的剖面，和 $j$ 无关。

## 接续证明

[纯法向光滑流](../MaterialGrowth/README.zh.md)消去切向速度并验证时空联合光滑性和相同的长度增长率。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.DrivenGrowthAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1153 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/DrivenGrowthAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 3877 个声明，其中 2698 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
