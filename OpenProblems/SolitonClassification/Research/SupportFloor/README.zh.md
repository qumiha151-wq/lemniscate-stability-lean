# 支撑周期的五项下界与半圈条件

[统一下界](../../SolitonClassification/Limits/SupportFloor.lean) · [转角条件](../../SolitonClassification/Limits/TurnQuantization.lean) · [例外的定义](../../SolitonClassification/Limits/TwoRoots.lean) · [核验记录](verification.json)

仍用 $A^2$ 表示最大应力，$m$ 表示最小应力与最大应力之比。给定任意正的支撑周期，设其实际弧长为 $\ell$，$E=\int k^2/2\,ds$，$V=\int|k|\,ds$，变号拐点数为 $N_0$，所有不同曲率零点的个数为 $N$。计数用半开区间，起点任选。

**本页只排除一种情形。** 如果这条轮廓存在一个恰有两个变号拐点的支撑周期，就将整条轮廓排除。这个条件可直接从原曲线读取。[双拐点刚性定理](../SingleCycle/README.zh.md)保证所有旋转系数非零的解自动符合要求。对于完整闭合周期，不加这个排除条件也有[长度](../Period/README.zh.md)、[能量](../Bending/README.zh.md)和[拐点数](../Inflections/README.zh.md)的下界。

## 不限制周期长度的估计

用 $P$ 表示 [Lean 四次振子的完整周期](../../SolitonClassification/Limits/Oval.lean)。记 $I_j(t)=\int_0^{2\pi}(\cos^2 x+t^2\sin^2 x)^{j/2}\,dx$，$\kappa_*=\sqrt{3\pi/8}$。给定任意 $\varepsilon>0$，峰值应力充分大后，下表每个量都严格大于右栏减去 $\varepsilon$。同一个应力门槛对所有起点和支撑周期有效，允许 $m=0$ 或周期无界。

| 测量值 | 下界主项 |
| --- | --- |
| $\ell/A$ | $I_1(\sqrt m)/(2\omega)$ |
| $E/A^3$ | $\gamma I_3(\sqrt m)/(2\omega)$ |
| $N_0/A^2$ | $(1+m)\kappa_*$ |
| $N/A^2$ | $(1+m)\kappa_*$ |
| $V/A^2$ | $\pi(1+m)\kappa_*$ |

因此 $\ell/A>(2+m)/\omega-\varepsilon$，$N_0/A^2>(1+m)\kappa_*-\varepsilon$。若只给定统一下界 $m\ge\delta>0$，可在这两条估计中直接代入 $\delta$。

## 有界转角下的进一步结论

再给定 $m\ge\delta>0$ 和上界 $B$。如果 $\ell/A$ 或绝对总转角 $|\alpha|$ 至少有一个不超过 $B$，则当峰值应力充分大时，有正整数 $j$ 满足

$$
\big||\alpha|-j\pi\big|<\varepsilon.
$$

[这一结论](../../SolitonClassification/Limits/TurnQuantization.lean)覆盖圆形极限。更精确的二阶角度修正与特殊轴比的选取仍需额外论证。

## 为什么同一组公式能涵盖不同极限

- **非圆椭圆。** 应力回到峰值要求时钟走过整数个半圈。
- **圆形极限。** 用[原曲线上的应力和位置](../../SolitonClassification/Limits/PhysicalState.lean)确定平衡点。根据[精确计数](../PhasePeriod/README.zh.md)，一次支撑周期的相位时长等于 $PN_0/(\sqrt2 A^2)$，在圆形极限中与 $\ell/A$ 有同一个极限。由[相邻振荡之差的极限方程](../Multiple/README.zh.md)得到半圈条件。
- **直径型极限。** 峰值两侧的完整穿越恰好给出 $m=0$ 时的三个[半圈积分](../../SolitonClassification/Limits/HalfArc.lean)。任何极限周期至少能容纳这次穿越。

在每种情况下，先截取上述一段弧，若实际周期略短，就[截到实际周期的长度](../../SolitonClassification/Limits/TruncateWindow.lean)。这个截取不改变所需极限。将短弧移入任意一个周期，[零点不会合并](../../SolitonClassification/Limits/WindowCounts.lean)，[非负积分只会增加](../../SolitonClassification/Limits/WindowIntegrals.lean)。最后用最小应力比例与极限轴比之间的[单侧比较](../../SolitonClassification/Limits/WindowLimits.lean)回到原曲线上。整个证明无需控制长周期中的全部振荡。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.SupportFloorAudit`。本组 21 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 450 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/SupportFloorAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 1802 个声明，其中 1402 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
