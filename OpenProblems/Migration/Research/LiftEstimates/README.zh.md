# 式（4.10）中两端抬升的全部估计

[`Lift.original` 和 `Lift.at_scale`](../../Migration/Carrier/EvenHeat/LiftEstimates.lean) 处理文稿指定的初值
$$
 l(q)=\frac Hn\chi\!\left(\frac{n(1-|\cos q|)}{W}\right),\qquad
 H=n^{19/100},\quad W=n^{61/100},\quad \rho=\sqrt{W/n}.
$$
其中 $\chi(x)$ 取为光滑过渡函数在 $3-x$ 的值，$x\le 2$ 时为一，$x\ge 3$ 时为零。对于任意固定的 $1\le K\le J$、$0\le\alpha\le1/2$、$n\ge2$ 且 $n^{39/200}\ge8$，令 $b_2$ 为终值 $l-\langle l\rangle$ 的反射热解。

| 控制的量 | 常数以外的上界 |
| --- | --- |
| $b_2$ | $n^{-0.81}$ |
| $\partial_q b_2$ | $n^{-0.615}$ |
| $\partial_q^2 b_2$ 以及 $\partial_q b_2/\sin q$ 的连续延拓 | $n^{-0.42}$ |
| $G\,\partial_q^a b_2$，$0\le a\le2$，$G$ 连续且 $\lvert G(q)\rvert\le B(2\lvert\sin q\rvert)^4$ | $B\,n^{-1.005}$ |
| 去掉的平均值的绝对值 | $n^{-1.005}$ |

前四行都是带反演等式的时间傅里叶密度估计。任意有界连续、支撑远离转弯处的乘子都适用第四行，见 [`Off.separated`](../../Migration/Carrier/EvenHeat/EvenOffTurns.lean)。

## 为什么绝对值没有引入尖点

[`Lift.smooth` 和 `Lift.rescaled`](../../Migration/Carrier/EvenHeat/FlatLift.lean) 先在余弦零点的邻域上证明截断恒为零，再在一个周期内作换元 $q=\rho x$。利用
$$
 \frac{1-\cos(\rho x)}{\rho^2}=\frac{x^2}{2}
 \left(\int_0^1\cos(t\rho x/2)\,dt\right)^2
$$
可把初值写成[共同紧支撑的光滑族](../LocalizedCoefficient/README.zh.md)。全局三阶尺度由 $H/n$ 依次除以 $1,\rho,\rho^2$ 得出，局部三项和平均值则共同带有因子 $H\rho/n$。

## 接续证明

[两个偶热解的平均值和一半增益](../HalfGain/README.zh.md)证明整圆平均与半周期平均相等，并给出两项的终值。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.EvenHeat.LiftEstimatesAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 37 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/EvenHeat/LiftEstimatesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.EvenHeat` 中 371 个声明，其中 294 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
