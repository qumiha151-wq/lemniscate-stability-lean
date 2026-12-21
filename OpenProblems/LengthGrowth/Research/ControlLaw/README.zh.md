# 右端校正满足的时空方程

[`Closing.correction`](../../LengthGrowth/TwoEnds/PulseEstimate.lean) 构造从两项读数 $z$ 到右侧时空解 $v_z$ 的有界线性映射。它以[空间校正](../ControlFields/README.zh.md)为基础，同时满足

$$
\mathcal L_{\rm ref}v_z=Fz,\qquad
\beta_+v_z(0)=z,\qquad
\|v_z\|_X\le B\,|z|/\sqrt l.
$$

这里 $F$ 就是[联合系统](../ClosureSystem/README.zh.md)已用的残差映射。常数 $B$ 依赖于轮廓和权重指数，独立于初始长度和转数。

## 时间导数

设 $u=e^{\eta t}v_z$、$q=e^{\eta t}\partial_t v_z$。在固定 $x$ 处 $\partial_t u=q+\eta u$。[弱导数定理](../../LengthGrowth/TwoEnds/SmoothWeak.lean)将这一点态公式化为移动区间上的复测试函数恒等式

$$
\int_0^\infty \int_0^{L(t)}
\left(\overline{\partial_t\varphi}\,u+
\overline{\varphi}(q+\eta u)\right)dx\,dt=0.
$$

测试函数在条带外为零。固定空间点分部积分后，可由[换序定理](../../LengthGrowth/TwoEnds/StripPair.lean)恢复移动区间上的积分。[时间分量](../../LengthGrowth/TwoEnds/PulseRates.lean)还满足 $\|q\|_{L^2_{t,x}}\le9(M+(2+D)N)|z|/\sqrt l$。

## 方程和初值

[参考方程](../../LengthGrowth/TwoEnds/PulseLaw.lean)使用 $q$ 作为时间分量，已计入导数与指数权重之间的差。局部化的非局部项在校正函数上消失。[初值读数](../../LengthGrowth/TwoEnds/PulseReading.lean)由连续 $L^2$ 轨道的零时刻取值计算，两个分量都精确等于指定的数。

## 接续证明

[双端受约束右逆](../JointReference/README.zh.md)将校正项加入双端参考方程的解。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.ControlLawAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 943 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/ControlLawAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 1848 个声明，其中 1301 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
