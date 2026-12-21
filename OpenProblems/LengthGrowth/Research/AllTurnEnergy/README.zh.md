# 每个整数转数下的弯曲能量与曲率峰值

[`Motion.all_turn_energy`](../../LengthGrowth/TwoEnds/AllTurnEnergy.lean) 给出同一个剖面 $U$ 和频率 $\omega$。对每个指定的整数转数，都有一条时空光滑的纯法向自由弹性流，始终恰有六个简单拐点，同时满足下列极限。记物理长度为 $L$，弯曲能量为 $E=\frac12\int k^2\,ds$，$\rho=(1+2t)^{1/4}$。

$$
 \frac{\rho E}{\log t}\to\omega,\qquad
 \frac{2LE}{(\log t)^2}\to4\omega^2,\qquad
 \rho\max |k|\to \max_{\mathbb R}|U|>\frac75.
$$

[最大值证明](../../LengthGrowth/TwoEnds/SignedPeak.lean)用两臂对实轴的穷尽和全弧上的一致曲率误差。每一时刻都有取到绝对曲率峰值的点，剖面的峰值可在 $[0,112]$ 上取到。

## 有限修正项

光滑解从原轨道的物理时刻 $1$ 开始。用对应的精确尺度 $r=(e^2+2(t+1))^{1/4}$，[联合展开](../../LengthGrowth/TwoEnds/SignedOffsets.lean)给出一个依赖于轨道的实数 $d$，使得

$$
 \frac{L}{2r}-\omega\log t\to d,\qquad
 rE-\omega\log t\to d+2\int_0^\infty (U(s)^2-1)\,ds.
$$

两臂的长度允许不同。由于 $U$ 为奇函数，平方后的偏差为偶函数，且在半轴上[绝对可积](../../LengthGrowth/TwoEnds/ProfileOffset.lean)。[两段积分](../../LengthGrowth/TwoEnds/ProfileIntegral.lean)各给出同一常数，长度乘以[一致误差](../../LengthGrowth/TwoEnds/IntegralError.lean)趋于零。[反射与换参](../../LengthGrowth/TwoEnds/MaterialBending.lean)给出的倍数 $2$ 和能量定义中的 $1/2$ 抵消。这就得到[精确的能量差](../../LengthGrowth/TwoEnds/BendingCorrection.lean)。

## 接续证明

[端点高度极限](../OuterHeight/README.zh.md)从端点力的时间积分估计确定反射轴上的位置。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.AllTurnEnergyAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1225 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/AllTurnEnergyAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 4150 个声明，其中 2910 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
