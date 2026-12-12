# 同时指定两个初始积分的移动区间解

[主定理 joint_moving_inverse](../../LengthGrowth/ActualFlow/GateMain.lean) 将[移动区间参考方程](MovingInverse.md)与[两个显式修正函数](ExactClosure.md)接在一起。给定外力和任意两个实数，可以同时满足参考方程和两个线性初始条件。原研究稿中为每个条件另解一个齐次演化问题的步骤可以省去。

## 哪两个条件

在初始区间 $[0,R]$ 上记

$$
 \beta(u)=\left(\int_0^R u(x)\,dx,\ \int_0^R c(x)u(x)\,dx\right).
$$

第一项是总转角的变化量。第二项可用作位置闭合的一阶变分。定理允许任意连续实权函数 $c$，只要求 $|c|\le D$，并在 $[R/2,3R/4]$ 上满足

$$
 c(x)=C-\cos(R-x).
$$

这正是末段为圆弧时要使用的形式。常数 $C$ 不需要预先求出数值。给定 $D$ 后，初始长度阈值和估计常数均与所选权函数无关。最简单的具体例子是 $c(x)=-\cos(R-x)$，见同一文件的 circle_sensor。

## 把方程和两个约束放在一起求解

令 $S$ 表示移动参考问题的右逆，$U(0)$ 表示它的初始迹，$P=\beta U(0)$，其中 $\beta$ 读取第零分量。设 $w,v$ 是已经验证的两个空间函数。令 $L(t)=R+\omega t$，取光滑度达到四阶的两个修正项

$$
 b_0(t,x)=e^{-2t}w(L(t)-x),\qquad
 b_1(t,x)=e^{-t/2}v(L(t)-x).
$$

它们的初始积分向量分别为 $(1,C)$ 和 $(0,1)$。给定 $z=(z_0,z_1)$，定义

$$
 b_z=z_0 b_0+(z_1-Cz_0)b_1.
$$

于是 $\beta(b_z(0))=z$。[GateObserve](../../LengthGrowth/ActualFlow/GateObserve.lean) 和 [GateOutput](../../LengthGrowth/ActualFlow/GateOutput.lean) 在实际空间 $L^2$ 上证明积分公式及其与连续初值的相容性。

记 $Fz$ 为将 $b_z$ 代入参考方程所得的加权残差。两个修正函数都远离中心，单侧积分项没有贡献。[GateShift](../../LengthGrowth/ActualFlow/GateShift.lean) 证明了这一点和全部局部项的恒等式。[GateCost](../../LengthGrowth/ActualFlow/GateCost.lean)、[GateModes](../../LengthGrowth/ActualFlow/GateModes.lean)、[GateResidual](../../LengthGrowth/ActualFlow/GateResidual.lean) 与 [GateNorm](../../LengthGrowth/ActualFlow/GateNorm.lean) 将连续函数的估计转成时空算子范数界。

$$
 \|P\|\le B\sqrt R,\qquad \|F\|\le \frac{A}{R\sqrt R}.
$$

原始外力为 $g$，指定的两个初始积分为 $h$。现在只要求一个修正外力 $f$ 和两个系数 $z$ 满足

$$
 f+Fz=g,\qquad Pf+z=h.
$$

消去 $z$ 后得到 $(I-FP)f=g-Fh$。因为 $\|FP\|\le AB/R$，所以 $R\ge 2AB$ 时逆算子范数至多为 2。这里不需要逐个估算频率、求解额外的时间方程，或对几何数据作数值求根。

[GateBlock](../../LengthGrowth/ActualFlow/GateBlock.lean) 和 [GateScale](../../LengthGrowth/ActualFlow/GateScale.lean) 给出一般代数步骤。[GateCouple](../../LengthGrowth/ActualFlow/GateCouple.lean) 与 [GateCorrect](../../LengthGrowth/ActualFlow/GateCorrect.lean) 将它们用于具体的线性算子。

## 定理实际输出

输出坐标是 $Y=S f$ 和 $z$，另有 $Y$ 的连续时间截面 $U(t)$。这些量实线性地依赖 $(g,h)$。对所有 $t\ge0$ 有

$$
 \|Y\|+\|U(t)\|+\frac{\|z\|}{\sqrt R}
 \le K\left(\|g\|+\frac{\|h\|}{\sqrt R}\right).
$$

加上显式函数 $b_z$ 之后的各阶空间量和物理时间导数由 shiftSpace 和 shiftTime 给出。这里使用与移动区间求解器相同的指数权重。定理直接证明修正后的分量满足参考方程的实部等式，初始函数 startFn 的两个积分精确等于 $h$。范数采用上面的分解坐标。$Y$ 的弱正则性和两个显式修正函数的性质分别保留在 Regular 与 Modes 中。

**适用范围**　此处指定的是线性积分条件。实际闭合的位置约束包含非线性余项，参考算子与实际运动方程的差也需估计。要将结果用于闭曲线长期增长，还须控制这些项并验证几何重构。

[本次 Lean 审计记录](JointObservationsVerification.json)
