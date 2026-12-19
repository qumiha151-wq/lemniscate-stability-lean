# 零转数的低能曲线离双扭线有多近

[主定理](BernoulliFlow/EntryTheorem.lean) · [实际流的切片](BernoulliFlow/EntryFlow.lean) · [核验记录](entry-verification.json) · [两种极限形状](../Research/NashDeficit/README.zh.md)

**定理。** 设光滑闭浸入平面曲线的转数为零，长度为 $L$，有向曲率为 $\kappa$。假设

$$
U=L\int\kappa^2\,ds\le 4\pi^2+74 .
$$

取 $x=2\pi s/L$，$k(x)=(L/2\pi)\kappa(Lx/2\pi)$。用同一规则归一化一次覆盖的伯努利双扭线，记所得曲率为 $K$。则存在弧长相位 $a$，使

$$
\left(\frac{1}{2\pi}\int_0^{2\pi}|k(x+a)-K(x)|^2\,dx\right)^{1/2}<0.299 .
$$

这个界改进了[研究稿](../Research/NashDeficit/TwoShapes.tex)中的 $0.324$。曲线无需对称，也无需满足自相似方程。对全时法向自由弹性流，可在任一满足能量条件的时刻使用本定理。定理本身只描述该时刻的形状。

## 证明的两个估计

以下范数均使用归一化的周期平均 $\langle\cdot\rangle$。选择四项试探曲率

$$
P=2.39122\sin x-0.10779\sin 3x+0.00466\sin 5x-0.00020\sin 7x .
$$

### 1. 从闭合条件推出 $\|k-P\|_2<0.2985$

[对齐第一谐波](BernoulliFlow/EntryPhase.lean)后，把切角写成 $\theta=\psi+f$。其中 $\psi$ 是[四项比较角](../../SolitonClassification/SolitonClassification/Turning/Angle.lean)，写 $W=\psi'$。只使用它已经核验的[误差和谐波界](../../SolitonClassification/SolitonClassification/Turning/Tracking.lean)。由曲线闭合和能量条件先得到 $\|f\|_2\le0.13$ 与 $|f|\le0.5$。

再对闭合等式 $\langle\cos\theta\rangle=0$ 使用带余项的二阶展开。令

$$
V=0.97\cdot2.184(0.21-0.8\cos 2x+0.5/3),\qquad
r=0.53P'-0.50W' .
$$

[势函数估计](BernoulliFlow/EntryPotential.lean)和分部积分给出

$$
0.53\|k-P\|_2^2\le
0.53\|W-P\|_2^2+0.02814+
2\langle rf\rangle+\langle Vf^2\rangle-0.47\|f'\|_2^2 .
$$

关键是保留第一余弦系数对势能的贡献。对均值和第一正弦系数均为零的任意周期函数 $g$，有[统一下界](BernoulliFlow/EntryCoercivity.lean)

$$
0.47\|g'\|_2^2-\langle Vg^2\rangle\ge0.08\|g\|_2^2 .
$$

将它用于 $g=f-Y$，其中

$$
Y=0.0581\cos x+0.0617\cos 3x-0.0107\cos 5x+0.0009\cos 7x .
$$

[三角恒等式](BernoulliFlow/EntryDual.lean)给出 $\|r+0.47Y''+VY\|_2\le0.00065$。[配方](BernoulliFlow/EntryShift.lean)把上面后三项之和控制在 $0.010602$ 以内，且 $\|W-P\|_2^2\le0.015784$。

### 2. 从微分方程推出 $\|K-P\|_2<0.00025$

[真实双扭线的曲率](BernoulliFlow/EntryClock.lean)满足 $K''=-2K^3/9$，且[能量](BernoulliFlow/EntryEnergy.lean)给出 $\|K\|_2^2=9/\pi$。直接展开 $P''+2P^3/9$ 得到[余项范数](BernoulliFlow/EntryResidual.lean)至多 $0.00049$。令 $h=K-P$，$d=\|h\|_2$。分部积分并用 $|K|,|P|\le3$ 得

$$
\|h'\|_2^2\le6d^2+0.00049d .
$$

两条曲率都是奇函数且满足半周期反号。若 $d\ge0.00025$，利用精确能量和 $P$ 的第一正弦项可以证明 $|\langle h\sin x\rangle|\le0.22d$，见[第一谐波估计](BernoulliFlow/EntryScale.lean)。剩余频率至少为三，故[谱隙](BernoulliFlow/EntryGap.lean)给出

$$
9d^2\le\|h'\|_2^2+16\langle h\sin x\rangle^2.
$$

上述两个不等式[相互矛盾](BernoulliFlow/EntryOscillator.lean)。因此 $d<0.00025$。两段误差相加小于 $0.299$。全部小数在 Lean 中按有理数处理。证明只用三角多项式的有限乘法和周期不等式，无需计算椭圆函数的傅里叶系数。

## 核验

在本目录使用 Lean 4.33.1 运行 `lake build BernoulliFlow`。本次核验编译了 16 个证明模块、[公理检查](BernoulliFlow/EntryAudit.lean)和聚合入口，均无警告。含依赖共 389 个模块，复用项已核对源码、编译对象和直接依赖的 SHA-256。新增命名空间共 146 个声明，含 114 个定理。公理限于 `propext`、`Classical.choice` 和 `Quot.sound`。
