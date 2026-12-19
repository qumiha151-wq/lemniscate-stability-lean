# 双拐点解的刚性与旋转解的下界

[原曲线上的唯一性](../../SolitonClassification/Limits/ShortRigidity.lean) · [旋转解的估计](../../SolitonClassification/Limits/MixedSupport.lean) · [相位反射](../../SolitonClassification/Limits/ReflectionRigidity.lean) · [核验记录](verification.json)

设 $H=A^2$ 为峰值应力。对[两种标准归一化下的闭合浸入曲线](../../SolitonClassification/Limits/HighProfile.lean)，以下结论在 $H$ 充分大时成立。支撑周期允许位置和切向一起转过一个角度，因而可能比曲线的闭合周期短。

## 两个变号拐点会迫使旋转系数为零

若存在一个支撑周期恰好有两个变号拐点，则伸缩和旋转系数分别为 $a=1$、$b=0$。在应力方向构成的正交标架中，归一化位置的横向分量始终同号。

给定相同的 $H$ 和横向分量符号，至多有一条这样的有向曲线，允许绕相似中心旋转和改变弧长起点。准确地说，存在 $|\rho|=1$ 和实数 $s$，使所有 $u$ 都满足

$$
X_1(u+s)=\rho X_2(u),\qquad
T_1(u+s)=\rho T_2(u),\qquad
k_1(u+s)=k_2(u).
$$

比较的是定义在整条实轴上的周期延拓。命题不要求两条曲线选用相同的覆盖次数，也不声称每个 $H$ 都对应闭合曲线。

## 对混合旋转伸缩解的推论

只要 $b\ne0$，[五项支撑周期下界](../SupportFloor/README.zh.md)同时适用于所有支撑周期。这里对 $|b|$ 没有正下界要求，允许最小应力为零。若最小与最大应力之比有固定正下界，且归一化周期或绝对转角有统一上界，则绝对转角趋近正整数倍的 $\pi$。这两条结论都无需再检查拐点个数。

## 证明中的关键比较

1. [短周期估计](../../SolitonClassification/Limits/ShortSupport.lean)说明，两个变号拐点已足以使最小与最大应力之比趋于一。相位状态在整条实轴上一致接近 $(0,q,1,1,0)$，其中 $q^2=3\gamma$。
2. 用最大差值归一化同频的两个单周期解。由于周期趋于零，归一化差的极限是[范数为一的常向量](../../SolitonClassification/Limits/FixedGap.lean)，它满足平均方程的线性化。若伸缩系数相等，且两解在某一共同相位应力相等，两个尺度方向就同时消失。[矩阵的核](../../SolitonClassification/Limits/CircularKernel.lean)中只剩零向量，矛盾。
3. 正峰两侧的反射会改变纵向分量和 $b$ 的符号，保留伸缩系数和峰所在相位的应力。由[局部唯一性](../../SolitonClassification/Limits/SingleUniqueness.lean)，反射前后相同，故 $b=0$。
4. 两条解若峰值相同，其归一化应力都以一为最大值。即使峰出现在不同相位，[介值定理](../../SolitonClassification/Limits/ComparablePeaks.lean)也给出一个共同相位，两者应力相等。再用一次唯一性，最后[转回原弧长](../../SolitonClassification/Limits/RotateCurve.lean)。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.SingleCycleAudit`。本组 23 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 472 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/SingleCycleAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 1865 个声明，其中 1457 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
