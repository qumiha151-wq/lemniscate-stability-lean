# 从曲率和弧长出发的解析证明

[各问题进度](README.md) · [Miura 与 Wheeler 的原问题](https://arxiv.org/html/2404.12619v3#S1.SS2)

以下用 $s$ 表示弧长，$k$ 表示带符号曲率，$T,N$ 表示单位切向和左法向。令

$$
F=k_{ss}+\frac12 k^3,\qquad E=\frac12\int k^2\,ds,\qquad D=\int F^2\,ds .
$$

自由弹性流的法向速度是 $-F$。两条证明都利用了力的结构。自相似分类用它比较两段曲线的转角，长度证明用它衡量不同弧长尺度上弯曲能量的变化。

## 什么时候必定是伯努利双扭线？

若一个闭合自相似解处处满足

$$
kF\le\frac5{18}k^4 ,
$$

它就是伯努利双扭线的一次或多次覆盖。相似运动只有绕固定中心的膨胀，没有旋转分量。这个定理允许任意能量、转数和覆盖次数。**这一方向的证明已通过 Lean**，无需数值射击。

关键在于一段从拐点出发又返回同一点的弧。调整方向使弧内曲率为正，取 $\theta_s=k$，起始转角为零。考虑

$$
W=k_s\sin(2\theta/3)-\frac13 k^2\cos(2\theta/3).
$$

直接求导得到

$$
W_s=(k_{ss}+2k^3/9)\sin(2\theta/3).
$$

只要转角尚未达到 $3\pi/2$，右边就非正。若在弧内提前达到这个角度，$W$ 就等于 $k^2/3>0$，与 $W$ 从零开始不增矛盾。另一个方向需要用到闭合。若总转角小于 $3\pi/2$，把弧的位移投影到转角恰好过半时的切向上，前后两半的投影均严格为正，弧无法返回。因而总转角只能恰为 $3\pi/2$。这时 $W$ 首尾同为零，于是整段上 $k_{ss}+2k^3/9=0$，正是双扭线的曲率方程。

从一般自相似方程排除平移、旋转并证明存在上述返回弧，是证明中另一个关键环节。[完整推导](SolitonClassification/Research/BernoulliComparison/BernoulliComparison.md)和 [Lean 主定理](SolitonClassification/SolitonClassification/BernoulliCubicUpper.lean)均包含这一环节。对于某处严格超过该阈值的形状，完整分类仍待解决。

## 任意初值的长度和能量

对任意全时光滑闭浸入自由弹性流，存在与初始曲线无关的常数 $\beta>0$，使得

$$
L(t)\le C_X(1+t)^{1/2-\beta/4},\qquad
E(t)\le C_X(1+t)^{-\beta/(6-2\beta)} .
$$

这里 $C_X$ 可以依赖初始曲线。证明给出充分小的正指数存在，未计算最优值。特别地，弯曲能量趋于零。该结论不需要小能量、对称性或固定转数。**这是解析文稿的结论，Lean 已核验其中若干步骤。**

仅用 $E'=-D$ 和 $|L'|^2\le 2ED$ 就可以推出平方根上界。要进一步降低指数，需要知道曲线的哪些部分正在释放能量。向量

$$
S=\frac{k^2}{2}T+k_sN
$$

满足 $S_s=FN$。在 $F$ 很小的一段弧上，$S$ 几乎恒定，但曲率仍可能快速振荡。证明把局部弯曲能量和单位切向同时平均。平均核专门选成能消去恒定 $S$ 模型的非零谐波，随后利用齐次性让模型的一阶误差精确消失。这一步把几何近似的代价控制在实际耗散的量级。

接着在每个点选取半径 $a$，使长度为 $a$ 这一尺度上的局部加权弯曲能量乘以 $a$ 恰好等于一。用小正幂 $a^\beta$ 对能量和耗散加权，可以同时控制每个时刻的加权能量以及所有时间的加权耗散。最后在观察时间 $t$ 选取弧长尺度 $t^{1/4}$，分别估计低弯曲区域的长度与其余区域的长度，得到上述幂次。

* [平均方法与能量趋零](LengthGrowth/Research/ArclengthAveraging/BendingDecayByAveraging.md)和[长度幂次估计](LengthGrowth/Research/ArclengthAveraging/PowerBound.md)给出书面证明。
* Lean 已证明[平均半径的存在唯一性](LengthGrowth/LengthGrowth/ActualFlow/AveragingRadius.lean)、[耗散项的吸收](LengthGrowth/LengthGrowth/ActualFlow/AveragedAbsorption.lean)、[从微分估计推出长度上界](LengthGrowth/LengthGrowth/ActualFlow/AveragedFlowTransfer.lean)和[从加权能量上界推出能量衰减](LengthGrowth/LengthGrowth/ActualFlow/AveragedEnergyDecay.lean)。平均泛函的变分、其系数的局部估计与跨尺度积分仍有形式化工作。
* [四次根上界的等价条件](LengthGrowth/Research/ArclengthAveraging/CriticalScaleDissipation.md)把原问题化成一个具体问题。沿同一条流，最大绝对曲率与弯曲能量之比是否始终有正下界？

### 为什么还不能取 $\beta=1$？

即使对膨胀圆，半径也满足 $R^4=R_0^4+2t$，而 $a$ 正比于 $R$，$D=\pi/(2R^5)$。所以 $\int_0^\infty aD\,dt$ 按对数发散。圆本身满足四次根长度律，却已经违反了把小正幂直接换成一所需的全时耗散界。这个例子指出了需要改动的具体步骤。

## 整体迁移与质心逃逸

质心逃逸已有[完整的 Lean 核验](CentroidEscape/FullVerification.txt)。质心可以趋于无穷远，并不能直接推出整条曲线会跨过一条直线。

自由流的[整体迁移正例](Migration/Research/UnforcedFlow/CertifiedMigration.md)目前仍使用计算机辅助证明。新加入的 [Lean 拼接定理](Migration/Research/UnforcedFlow/QuarterValidation.md)说明，若四个子区间的局部误差和收缩估计成立，它们控制的是同一条真实解。另有[首时刻误差](Migration/Research/UnforcedFlow/RiccatiForm/FirstLaunch.md)已由具体的初始曲线推出。整个时间区间的终点分离尚未在 Lean 中证明。[正长度惩罚下的迁移](PenalizedMigration/Research/ExplicitPenalty/README.md)单列在另一项目中。
