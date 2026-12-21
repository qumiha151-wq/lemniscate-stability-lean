# 任意整数转数下的长度、能量与圆周极限

[**Lean 总定理**](../../LengthGrowth/TwoEnds/AllTurnLimits.lean) · [完整核验记录](verification.json) · [英文证明](../RotatingFront/AllTurning.md) · [返回长度问题](../../README.md)

[`Motion.all_turn_limits`](../../LengthGrowth/TwoEnds/AllTurnLimits.lean) 先选一个剖面 $U$ 及频率 $0.115035<\omega<0.115036$。对每个整数 $n$，存在转数为 $n$ 的全时间光滑闭浸入平面自由弹性流。对给定的 $n$，以下结论同时适用于**同一条纯法向解**。

| 结论 | 内容 |
| --- | --- |
| [拐点](../SixAllTurns/README.zh.md) | 每时刻恰有六个简单拐点，按一个参数周期计数。 |
| [长度](../MaterialGrowth/README.zh.md) | $L(t)\sim 2^{5/4}\omega\,t^{1/4}\log t$。 |
| [能量与曲率](../AllTurnEnergy/README.zh.md) | 写 $\rho=(1+2t)^{1/4}$，则 $\rho E/\log t\to\omega$，$2LE/\log^2 t\to4\omega^2$，$\rho\max\lvert k\rvert\to\max\lvert U\rvert>7/5$。另有长度与能量的有限修正项。 |
| [位置和分布](../../LengthGrowth/TwoEnds/PhysicalCircle.lean) | $\gamma/\rho$ 始终在固定圆盘内。把弧长归一化为概率后，位置分布弱收敛到单位圆上的均匀分布。 |

## 圆周极限的含义

对每个连续函数 $f:\mathbb C\to\mathbb R$ 都有

$$
 \lim_{t\to\infty}\frac{1}{L(t)}\int_{\gamma(t)}
   f\!\left(\frac{\gamma}{\rho}\right)ds
   =\frac{1}{2\pi}\int_0^{2\pi}f(e^{i\theta})\,d\theta .
$$

弧长积分保留重数。这个结论描述按弧长随机取点时的位置分布，曲线仍可自交。

## 证明路线

1. [中心极限和位置界](../ArcDisk/README.zh.md)固定了圆心。对任意方向的单位旋转，圆周平均保持不变。平移 $C$ 对 Lipschitz 常数至多为 $1$ 的测试函数造成的[平均误差](../../LengthGrowth/TwoEnds/CircleMotion.lean)至多是 $\lVert C\rVert$。
2. 对长度为 $r$ 的[单臂](../../LengthGrowth/TwoEnds/ArmAverage.lean)，平均误差至多为 $r\varepsilon(A+2)+(72A+4\pi)/r+\lVert C\rVert$，其中 $\varepsilon=e^{-\eta\tau}/100$。两臂分别趋于同一极限，故按[实际弧长比例](../../LengthGrowth/TwoEnds/ArcAverages.lean)合并后仍成立。
3. 闭合后得到原弧和[镜像](../../LengthGrowth/TwoEnds/ReflectionAverage.lean)的平均。保向换参的雅可比与弧长元配合，[归一化积分](../../LengthGrowth/TwoEnds/TransportAverage.lean)保持不变。
4. [物理尺度的圆盘界](../../LengthGrowth/TwoEnds/PhysicalRadius.lean)允许在紧集上逼近任意连续函数。[连续测试定理](../../LengthGrowth/Inflections/WeakCircle.lean)同时处理从构造所用尺度到 $\rho$ 的变换。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.AllTurnLimitsAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1256 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/AllTurnLimitsAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 4330 个声明，其中 3067 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
