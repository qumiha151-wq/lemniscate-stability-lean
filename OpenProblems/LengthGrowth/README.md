# 自由弹性流的长度增长

[Miura–Wheeler 的第 1.2 节](https://arxiv.org/pdf/2404.12619v3#page=4)问是否存在长度增长超出 $O(t^{1/4})$ 的自由弹性流。答案是肯定的。

[Lean 联合定理](LengthGrowth/TwoEnds/AllTurnLimits.lean) · [证明导读](Research/AllTurnLimits/README.zh.md) · [核验记录](Research/AllTurnLimits/verification.json) · [返回六个问题](../README.md)

**对任意指定的整数转数，都存在一族时空光滑的闭合浸入平面曲线，每个时刻恰有六个简单拐点，满足纯法向的自由弹性流方程，并且**
$$
 \lim_{t\to\infty}\frac{L(t)}{t^{1/4}\log t}=c>0 .
$$
这里 $L$ 是由平面坐标的空间导数计算的周长，按完整参数周期计，允许自交。

同一条解还满足[能量与曲率峰值极限](Research/AllTurnEnergy/README.zh.md)。以 $\rho=(1+2t)^{1/4}$ 缩小曲线，位置始终落在一个固定圆盘里，按弧长归一化的位置分布[弱收敛到单位圆上的均匀分布](LengthGrowth/TwoEnds/PhysicalCircle.lean)。转数只记录净转角，沿两臂的许多圈可以相互抵消。

## 转数为零的对称构造

**长度多出的对数因子来自反复绕圈。** 按 $t^{1/4}$ 的量级缩小这个转数为零的例子，直径趋于常数，水平宽度持续振荡，质心始终在原点。按弧长取平均时，位置分布却以 $1/\log t$ 的准确量级趋向单位圆上的均匀分布。切线坐标中的一次抵消给出一阶修正，一个三角形面积证明该修正确实可以随相位变化。[中文导读](Research/Winding/README.zh.md) · [英文证明](Research/Winding/Winding.tex) · [连续检验函数与联合定理](Research/AllTests/README.zh.md) · [Lean 主定理](LengthGrowth/Winding/Theorem.lean) · [完整核验](LengthGrowth/Winding/AxiomAudit.lean)

[六个拐点](Research/SixFlow/README.zh.md) · [能量与最大曲率](Research/EnergyPeaks/README.zh.md) · [加强定理](LengthGrowth/Inflections/SixInflections.lean) · [原定理](LengthGrowth/ActualFlow/SmoothOutcome.lean) · [单区间证明](Research/Barrier/README.zh.md) · [公理审计](Research/Barrier/verification.json) · [其他公开问题](../README.md)

## 趋圆判据和弹性力下界

**判断是否趋圆的六个等价条件。** 若从某时刻起，每个时刻都满足 $\min k\ge-7r/8$ 或 $\max k\le 7r/8$ 中至少一个条件，其中 $r$ 是当时的曲率均方根，则曲线按自然尺度缩小后趋向以固定原点为圆心的单位圆。若不趋圆，同时越过两个阈值的时刻在 $d\tau=r^4dt$ 下有正的占比下界。零转数时下界为 $59/8251$。还有只看能量的判据和精确耗散极限。[中文导读](Research/Threshold/README.zh.md) · [英文证明](Research/Threshold/Roundness.tex) · [Lean 总定理](LengthGrowth/Threshold/Theorem.lean)

**一个角度给出弹性力的单侧下界。** 设总转角 $K\ne0$。长度为 $L$ 的闭曲线满足 $\int |F|\,ds\ge |K|^3/(2L^2)$，$\int F^2\,ds\ge K^6/(4L^5)$。多重覆盖的圆恰好取等。比较曲率导数和一个角度的绝对值，还得到带余项的单侧估计和比较两个时刻长度的公式。105 个模块已通过 Lean 内核重放。[中文导读](Research/Turning/README.zh.md) · [五页证明](Research/Turning/Turning.tex) · [曲线与流](LengthGrowth/Turning/Evolution.lean)

## 所有解的上界

对任意实希尔伯特空间内的全时间光滑自由弹性闭曲线，存在普遍常数 $0<\beta<1/4$，使得

$$
 L(t)=O(t^{1/2-\beta/4}),\qquad E(t)=O(t^{-\beta/(6-2\beta)}).
$$

这里 $E$ 是曲率平方积分的一半。因此能量趋于零，长度与直径趋于无穷。上界和开头的存在性构造是两个独立证明。上界部分不需要初始剖面证书，运行 `lake build LengthGrowth.Scale.AxiomAudit` 可核验 39 个模块及 1,362 项声明。

[中文导读](Research/Scale/README.zh.md) · [英文证明](Research/Scale/Scale.tex) · [Lean 定理](LengthGrowth/Scale/Theorem.lean) · [核验记录](Research/Scale/verification.json)

## 先核对命题

1. [FreeLoop](LengthGrowth/ActualFlow/PureCurve.lean) 用正的参数速度、实值周期切角和两坐标定义浸入。列出曲率、两次弧长微分以及纯法向时间方程。
2. [planeLength](LengthGrowth/ActualFlow/LoopMetric.lean) 积分的是 $\sqrt{X_z^2+Y_z^2}$。参数周期取 $4$。令 $z=4u$ 即得单位圆的参数表示。
3. [smooth_growth_exists](LengthGrowth/ActualFlow/SmoothOutcome.lean) 同时断言全时间存在、两坐标在每个非负时刻联合光滑、上述正极限以及 $L\ne O(t^{1/4})$。它没有额外的存在性假设。

## 证明为什么可以简化

只需一个反例。选择转数零，在四分之一弧上把几何闭合化成一个终点横坐标 $q$。一次校正使 $q(0)=0$，演化方程给出 $q'=-q/2$。先在固定单位区间上对正弦频率分组，用同一不等式反复增阶，光滑后再反射。用一维常微分方程消去切向速度，最后从纯法向方程推出时空联合光滑性。

[初始剖面](Research/Barrier/README.zh.md)现在用一个完整区间上的 13 个多项式和一条误差不等式验证。[早期的 64 段构造](Research/RotatingFront/ShortShooting.md)保留作对照。长期演化不需要数值时间步进。加强定理另用一对权重验证零点个数。[任意转数的光滑初始曲线](Research/InitialLoops/README.zh.md)也已证明，每个周期恰有六个简单拐点。

对于一般转数，[式 (7) 的三行方程](Research/EquationSeven/README.zh.md)已在加权空间中联立求解，长度保持为正，位移趋于有限极限。[正时间光滑性](Research/NeumannSmoothing/README.zh.md)、[重构与换参](Research/MaterialGrowth/README.zh.md)和[拐点计数](Research/SixAllTurns/README.zh.md)共同给出任意转数下的光滑解。

## 有限时间段的相位与长度

[正应力下的相位](Research/MacroscopicPhase/README.zh.md)、[相位坐标与误差极限](Research/MarkedSquare/README.zh.md)和[长度恢复](Research/ActualRecovery/README.zh.md)使用同一条子列。若允许应力为零，[相位定理](Research/ZeroConclusion/README.zh.md)在附加的小应力耗散条件下成立。它允许空间跳跃，原相位在整个时钟区间上不增。这些条件性结论不影响上面的全局反例。

## 独立核验

本目录与其他公开问题的 Lean 工程相互独立。使用项目的 Lean 4.33.1 和清单固定的依赖，在此目录运行

```sh
lake build LengthGrowth.TwoEnds.AllTurnLimitsAudit
lake build LengthGrowth.LongChords.ZeroConclusionAudit
lake build LengthGrowth.Inflections.AllTestsAudit
lake build LengthGrowth.Inflections.EnergyPeaksAudit
lake build LengthGrowth.Inflections.SixFlowAudit
lake build LengthGrowth.Barrier.FlowAudit
```

[加强定理的核验记录](Research/SixFlow/verification.json)列出新增模块。原存在性构造的独立公理审计覆盖 7,928 项声明，允许的三项标准公理是 `propext`、`Classical.choice`、`Quot.sound`。较早版本的进度记录留作对照。
