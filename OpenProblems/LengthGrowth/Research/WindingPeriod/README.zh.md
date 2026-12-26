# 振荡器相位、绕数与极限周期

[原稿第 2 节](../LongChords/PhaseCoordinates.md) · [长度修正](../LengthFromStress/README.zh.md) · [极限周期的 Lean 证明](../../LengthGrowth/LongChords/WindingPeriod.lean)

## 从单位圆构造振荡器

取 $H(\theta)=\sqrt2\cos\theta$，令
$$
 A(\theta)=\int_0^\theta \frac{2\,dz}{\sqrt{2+H(z)^2}},\qquad U=H\circ A^{-1}.
$$
[`Rotor.deriv_orbit`、`deriv_momentum` 和 `cycle`](../../LengthGrowth/LongChords/QuarticClock.lean) 验证 $U''=-U^3/2$、$U(0)=\sqrt2$、$U'(0)=0$。周期 $P_0=A(2\pi)>0$。$b$ 取为 $U^2/2$ 的周期均值，严格为正，去均值后的周期原函数有界。

## 含受力项的精确相位

令 $r=\sqrt S$，$z=u/r$，$w=p/r^2$。归一化方程给出 $(z^2/2)^2+w^2=1$。取单位圆坐标
$$
 \left(\frac{z}{\sqrt2},\frac{-\sqrt2 w}{\sqrt{2+z^2}}\right).
$$
[`Normalized.phase`](../../LengthGrowth/LongChords/QuarticLift.lean) 先提升该单位向量，再复合 $A$。全过程不除以 $w$，因此包括 $U'=0$ 的点。[`State.phase` 与 `State.integral`](../../LengthGrowth/LongChords/StressFrequency.lean) 从 $\epsilon u_\sigma=p$、$p_\sigma=f-u^3/(2\epsilon)$ 推出
$$
 \phi_\sigma=r/\epsilon-z f/(2r^2),\qquad
 \phi(L)-\phi(0)=nP_0,\qquad
 \left|\int_0^L r\,d\sigma-\epsilon nP_0\right|
 \le \epsilon C^3\sqrt{C d}.
$$
$L$ 是归一化长度，$d=\int_0^L f^2$。`State.wave` 在给定弯曲坐标变换和应力模长关系时构造长度恢复使用的 `Wave`。

## 随时间不变的量

`Track.turns` 利用频率积分的连续性和介值定理，证明物理时间区间内绕数不变。弧长区间可随时间变化。`Track.energy_slice` 用总耗散界选取耗散受控时刻。`period_limit` 提取子列使 $b\epsilon_j n_jP_0\to\mathcal P>0$。`bounded_loss_limit` 识别任意耗散有界的时刻序列上的相位积分极限。

这里 `Track` 假设应力远离零、长度和半径有统一上下界、弧长坐标的曲率数据联合连续。所选子列上相位积分与极限空间导数的关系还需要应力恢复。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.WindingPeriodAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 205 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/WindingPeriodAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 1461 个声明，其中 1022 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
