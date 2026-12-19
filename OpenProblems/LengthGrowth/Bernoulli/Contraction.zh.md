# 双扭线附近的曲率耗散

[主定理](BernoulliFlow/StaticEstimate.lean) · [低能量给出的入口](Entry.zh.md) · [实际流的收缩](Evolution.zh.md) · [核验记录](contraction-verification.json)

## 能得到什么

设 $x$ 为周期 $2\pi$ 的归一化弧长坐标，尖括号表示周期平均，$\|u\|_2^2=\langle u^2\rangle$。设 $k$ 是闭曲线的归一化曲率，具有连续的二阶导数和周期切角。以 $K$ 表示一次覆盖伯努利双扭线的真实归一化曲率。记

$$
D=\min_a\langle(k(x)-K(x-a))^2\rangle .
$$

对**任意**取得最小值的 $a$，写 $h(x)=k(x)-K(x-a)$。若 $D\le 0.32504^2$，则存在均值为零的周期函数 $w$ 满足

$$
w'=kh',\qquad
\left\langle(h''+kw)\left(k''+\frac{k^3}2\right)\right\rangle\ge 0.029 D.
$$

Lean 定理名为 `BernoulliFlow.Contraction.static_estimate`。无需小的逐点曲率界、导数上界或对称性。仅要求存在周期切角，满足闭合条件 $\langle\cos\theta\rangle=\langle\sin\theta\rangle=0$，且 $\theta'=k$。[入口定理](BernoulliFlow/StaticEstimate.lean)给出 $4\pi^2\langle k^2\rangle\le 4\pi^2+74$ 时 $D<0.299^2$。

将半径从 $0.325$ 扩大到 $0.32504$，可以在初值落于原闭球边界时使用连续性。这里的常数足以提供严格耗散，无需使用早期稿件里更大的衰减常数。

## 证明中的三个步骤

**保留闭合条件和相位。** [最优相位](BernoulliFlow/Distance.lean)满足 $\langle hK'\rangle=0$，以下平移坐标使 $a=0$。取 $e'=h$ 和 $\langle e\rangle=0$。闭合条件约束第一余弦系数，最优相位约束第一正弦系数。对其余频率使用周期不等式即可得到[角度和投影估计](BernoulliFlow/AngularGap.lean)

$$
\|e\|_2\le0.51\|h\|_2,\qquad
|\langle hK\rangle|\le0.278\|h\|_2 .
$$

**把原函数当作未知量。** 用 $Z=Kh+h^2/2-w$，则 $Z'=K'h$。结合 $K''=-2K^3/9$，分部积分消掉[参考力的一阶项](BernoulliFlow/TubeBalance.lean)。令 $A=h''+kw$、$F=k''+k^3/2$ 和 $F_0=5K^3/18$。对 $A(F-F_0)$ 配方后，得到[一个平方项与低阶项](BernoulliFlow/TubeForce.lean)。低阶项可由前述角度估计和 $\|Z\|_2\le 2.15\|h\|_2$ 控制。若耗散已经大于目标，无需估计峰值。否则[二阶导数估计](BernoulliFlow/TubeRemainder.lean)和周期插值自动给出 [$\sup |h|\le1.64$](BernoulliFlow/TubePeak.lean)。

**对局部多项式验证非负性。** 令 $\rho$ 为参考曲线长度除以 $2\pi$。利用[守恒量](BernoulliFlow/LobeScale.lean)将 $u=K/(3\rho)$ 与 $v=K'/(3\rho^2)$ 约化到 $v^2=1-u^4$。调整长度单位后，[局部不等式](BernoulliFlow/DensityCheck.lean)由 [30 阶](BernoulliFlow/IntegerBlock30.lean)和 [34 阶](BernoulliFlow/IntegerBlock34.lean)两个整数二次型及系数恒等式给出。Lean 内核通过整数消元验证非负性，[消元正确性](BernoulliFlow/PositiveForm.lean)对任意实向量成立。系数的寻找无需纳入信任范围。对局部不等式积分时，[全导数](BernoulliFlow/WeightedPeriod.lean)积分为零，其中一项由角度估计控制，另一项来自 $Z-3K'e/4$ 的[方差估计](BernoulliFlow/PrimitiveShift.lean)。[换回原单位](BernoulliFlow/TubeDensity.lean)即得上述常数。

## 核验

在本目录用 Lean 4.33.1 运行 `lake build BernoulliFlow`。本次独立编译了 34 个证明模块、[公理检查](BernoulliFlow/ContractionAudit.lean)和项目入口，均无警告。合并后的依赖图含 478 个模块，复用项核对了源码、编译对象和直接依赖的 SHA-256。新增命名空间含 698 个声明，其中有 454 个定理。公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。
