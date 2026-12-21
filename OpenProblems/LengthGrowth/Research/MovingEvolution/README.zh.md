# 移动坐标下的曲率演化

[`Motion.reference_evolution`](../../LengthGrowth/TwoEnds/ReferenceEvolution.lean) 把[式 (7) 的固定点](../EquationSeven/README.zh.md)还原成两端各自向外的曲率演化。给定满足前沿条件的剖面，对充分大的 $R$ 和 $|n\pi|\le R$ 的所有整数 $n$ 都成立。

## 曲率方程与坐标速度

用 $H=K+v$ 表示单臂曲率，$s=s(t,x)$，$J=s_x$，$D=J^{-1}\partial_x$。在参考臂上，几乎处处有

$$
 H_t=-D^4H-\tfrac52 H^2D^2H-3H(DH)^2-\tfrac12 H^5
                  +\tfrac12 H+(G_b(H)+s_t)DH.
$$

这里 $H_t$ 是固定参考位置的时间弱导数。两臂的加权时间弱导数条件由 `ArmRegular.temporal` 保留。[`Wing.evolution`](../../LengthGrowth/TwoEnds/ArmPDE.lean) 使用[臂内的原函数公式](../../LengthGrowth/TwoEnds/InteriorPrimitive.lean)、[实部与线性化的恒等式](../../LengthGrowth/TwoEnds/RealLinearRow.lean)和[低阶代表](../../LengthGrowth/TwoEnds/JetReadings.lean)逐项消掉人工权重与受迫项。

[`Solution.travel`](../../LengthGrowth/TwoEnds/ChartMotion.lean) 证明 $s_t$ 确实是坐标映射的时间导数。位移从零开始，故初始坐标不变。

## 拼接与初值

[单臂曲率与内在斜率](../../LengthGrowth/TwoEnds/SignedCurvature.lean)对时间、空间联合连续。外端斜率为零。在中心，[两侧关系](../../LengthGrowth/TwoEnds/CenterCurvature.lean)为

$$
H_+(t,0)=-H_-(t,0),\qquad DH_+(t,0)=DH_-(t,0).
$$

换回从左向右的有向坐标，曲率及斜率在中心连续。[`Solution.matched`](../../LengthGrowth/TwoEnds/InitialCurvature.lean) 将初始总转角和投影条件落实到这些连续代表。由此进入研究稿第 5 节的正时间光滑性问题。

## 接续证明

[两臂的四阶空间导数](../ArmSections/README.zh.md)给出高阶导数的绝对连续代表、外端条件和中心迹的符号。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.MovingEvolutionAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1069 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/MovingEvolutionAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 3045 个声明，其中 2146 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
