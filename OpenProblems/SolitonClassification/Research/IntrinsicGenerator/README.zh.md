# 用曲率恢复相似运动，并判定镜面对称

这组结论适用于库中所有曲率非常数的闭合相似轮廓，无需高应力或小参数假设。

## 镜面判据

[`normal_iff`](../../SolitonClassification/Mirror/NormalCriterion.lean) 表明，以相似中心为原点，弧长参数 $s$ 是镜面标记当且仅当

$$ b=0,\qquad k_s(s)=0,\qquad X(s)\cdot T(s)=0. $$

[`mirror_iff_even`](../../SolitonClassification/Mirror/MirrorCriterion.lean) 给出等价条件，即曲率关于 $s$ 偶对称。此时镜轴是过原点的法线，反射可直接写为 $X(s-u)=-T(s)^2\overline{X(s+u)}$。同时，[任意正曲率周期都是支撑周期](../../SolitonClassification/Mirror/CurvaturePeriodsExact.lean)，两种周期只需统一弧长单位。

## 为什么曲率足够

设 $P=X\cdot T$，$Q=X\cdot N_{\rm left}$，相似运动的膨胀和旋转系数是 $a,b$。把标量力 $F=k_{ss}+k^3/2=-aQ-bP$ 与 $G=aP-bQ$ 放在一起，[直接求导](../../SolitonClassification/Mirror/ForceCompanion.lean)得

$$ F'=kG-b,\qquad G'=a-kF. $$

若两条曲线的曲率满足 $k_2(t)=r\eta k_1(s+rt)$，其中 $r\ne0,\ \eta=\pm1$，则 $F_2=r^3\eta F_1$。右边的量均在对应点取值。[差值](../../SolitonClassification/Mirror/GeneratorDifference.lean) $G_2-r^3G_1$ 是仿射函数，它与 $k_2$ 的乘积是常数。用 $k_2$ 在一个非零点及其一周期后的值比较，仿射函数的斜率只能为零。再用曲率非常数可知差值为零。由此[恢复两个系数](../../SolitonClassification/Mirror/GeneratorRecovery.lean)

$$ a_2=r^4a_1,\qquad b_2=r^4\eta b_1. $$

把第二条曲线取为第一条，在偶对称中心取 $r=\eta=-1$ 即得 $b=0$。[支撑量也由此恢复](../../SolitonClassification/Mirror/SupportRecovery.lean)。反向推导用 $(k,k_s,P,Q)$ 的[四维多项式系统唯一性](../../SolitonClassification/Mirror/SupportFlow.lean)，还得到比较两条曲线所需的初值判据 `match_normal`。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Mirror.IntrinsicGeneratorAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1309 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Mirror/IntrinsicGeneratorAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Selected.Family.Mirror` 中 465 个声明，其中 352 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
