# 高应力下的椭圆与直径

[Lean 结论](../../SolitonClassification/Limits/LimitShapes.lean) · [闭合长度与取等条件](../Period/README.zh.md) · [原研究稿第 2 节](../HighStress/EllipticLimits.tex) · [核验记录](verification.json) · [返回专题](../../../Topics.zh.md#旋转与高应力)

取任意一列非圆的闭合自相似浸入曲线。把相似中心放在原点，以弧长 $s$ 参数化。记单位切向和左法向为 $T,N$，有向曲率为 $k$。设膨胀率为 $a$、旋转率为 $b$，允许 $a^2+b^2=1$ 或 $a=1$。定义

$$
S=\tfrac12 k^2 T+k_sN,\qquad H=\max |S|,\qquad A=\sqrt H.
$$

选任意一个应力最大点 $s_0$，令 $Y(t)=X(s_0+At)/A$，$W(t)=S(s_0+At)/H$。这里的 $t$ 是缩放后的弧长。若 $H\to\infty$，则 $Y,W$ 有子列在每个紧区间上一致收敛。以下仍用 $Y,W$ 表示极限。记标准伯努利双扭线的一周长度为 $\ell$，设

$$
\gamma=\frac{4\pi}{\ell^2},\qquad \omega=\sqrt{\gamma/3},\qquad D=3\omega .
$$

## 极限的两种情形

| 判据 | 已由 Lean 证明的结论 |
| --- | --- |
| $Y(0)\ne0$ | 应力在整条实轴上都不为零。$Y$ 以恒定速率 $\gamma$ 反复绕行以原点为中心的椭圆，两个半轴长为 $D$ 和 $\lVert Y(0)\rVert$，允许相等。 |
| $Y(0)=0$ | 在 $W\ne0$ 的每个连通分支上，$Y$ 以速率 $\gamma$ 从一端经原点直达另一端，应力恰在该段的两端归零。不同分支的方向和长度可以分别描述。 |

第一行的[角度公式](../../SolitonClassification/Limits/Ellipse.lean)含角度严格递增且取遍实数的证明。第二行中[经过最大应力点的那一段](../../SolitonClassification/Limits/StraightPassages.lean)有显式公式

$$
Y(t)=\gamma t W(0),\qquad W(t)=(1-\omega^2t^2)W(0),
\qquad -1/\omega\le t\le1/\omega .
$$

这些结论不需要给出转数、对称性或最小应力。在 $W=0$ 且 $Y\ne0$ 的开区间上，[径向运动定理](../Radial/README.zh.md)给出速率为 1 的直线段和切线的一致收敛。非圆椭圆的轴比选择和相应实际闭曲线的构造是另外的问题。

## 为什么平均速度能精确算出

把平面视作复数。在应力不为零的一段，取 $E=W/|W|$。原曲线相对于应力方向的切线可写成 $T=E Z(g)$。这里 $g$ 随位置改变，[精确的相位方程](../../SolitonClassification/Limits/StressPhase.lean)在拐点处也成立。快速振荡的部分只用到一个周期解

$$
M'=V,\qquad V'=-2M^3,\qquad M^4+V^2=1,\qquad Z=M^2-iV .
$$

[双扭线的弧长曲率除以三](../../SolitonClassification/Limits/Oval.lean)恰好给出整个振荡轨道。已知的弯曲积分立即给出 $M^2$ 的[平均值](../../SolitonClassification/Limits/MeanSpeed.lean) $\gamma$。控制位置和应力只需两个[有界周期原函数](../../SolitonClassification/Limits/Correctors.lean)

$$
P'=Z-\gamma,\qquad Q'=Z^2+\tfrac13,\qquad
Q=-\tfrac23(MV+iM^3).
$$

用它们[消去快速振荡](../../SolitonClassification/Limits/AveragedLaw.lean)，得到[极限方程](../../SolitonClassification/Limits/EffectiveSystem.lean)

$$
Y'=\gamma E,\qquad W'=-\tfrac16(3Y+E^2\overline Y).
$$

这一步允许原曲线的单位切向不收敛。令 $U=3\omega W/\sqrt{|W|}$，用 $d\theta/dt=\omega/\sqrt{|W|}$ 换元，就有 $Y_\theta=U$，$U_\theta=-Y$。因此[角动量](../../SolitonClassification/Limits/AngularMomentum.lean)和 $|Y|^2+|U|^2$ 保持不变，给出上述两种情形。

## 复核

从[实际曲线](../../SolitonClassification/Limits/HighProfile.lean)出发，[尺度变换](../../SolitonClassification/Limits/ScaledProfile.lean)使用同一条曲线的位置与曲率。子列存在性由[半径界](../Radius/README.zh.md)、[旋转率衰减](../Decay/README.zh.md)和[紧性](../../SolitonClassification/Limits/GeneratorLimit.lean)推出。

在 [SolitonClassification](../../) 目录用 Lean 4.33.1 运行 `lake build SolitonClassification.Limits.LimitAudit`。新增 36 个模块均无警告，总依赖图含 231 个模块。已有依赖按源码、编译对象及直接依赖的 SHA-256 复用。[公理检查](../../SolitonClassification/Limits/LimitAudit.lean)覆盖 426 个声明，其中 316 个是定理。公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。
