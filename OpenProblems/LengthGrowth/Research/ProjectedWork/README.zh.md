# 速度的精确分解和应力做功

[原稿式 (3)、(9)、(11)](../LongChords/MacroscopicPhase.md) · [局部耗散](../SharpDissipation/README.zh.md) · [有限频率恒等式](../../LengthGrowth/LongChords/CenteredTransport.lean)

令 $X$ 表示位置的一个实分量，$\varphi$ 为周期 $C^1$ 函数。下面所有有限频率公式都在弯曲坐标上成立，省去下标 $j$。用 $\langle F\rangle$ 表示一个周期上的空间积分。

## 输运的配对

令
$$
G(y)=\int_0^y\varphi' X - y\langle\varphi' X\rangle-\varphi(y)X(y),
\qquad Q=G-\langle G\rangle .
$$
则 $Q_y=-\varphi X_y-\langle\varphi' X\rangle$。因 $q$ 与 $Q$ 均有零均值，两次常数项分别消失。由 $q_y$ 的精确公式得到
$$
m\langle\varphi qX_y\rangle
=\langle Qgf^2\rangle-\epsilon\langle Qguf\rangle.
$$
[`CenteredTransport`](../../LengthGrowth/LongChords/CenteredTransport.lean) 中的 `Equation.finite_equation` 把乘以时钟速度后的第一项与构造 $\nu$ 时的同一损失配对联系起来。$Q$ 的公式只需要位置本身，故一致收敛就足以处理该测试随频率的变化。

## 力的配对

[`MarkedVelocity`](../../LengthGrowth/LongChords/MarkedVelocity.lean) 完成标记力积分的坐标变换。[`VelocityCorrections`](../../LengthGrowth/LongChords/VelocityCorrections.lean) 将其分成式 (9) 的投影误差、主项和带显式小参数的余项。主项是
$$
-\frac{3b\alpha}{m}\langle\varphi S W_y\rangle.
$$
其中 $W$ 是应力的对应分量，$S$ 是应力向量的模。空间散度的配对只涉及 $\varphi'$。公式保留了精确的 $\epsilon$ 和 $m$ 次幂。

[`MovingTraction`](../../LengthGrowth/LongChords/MovingTraction.lean) 证明在耗散有界的切片序列上，极限应力有平方可积导数。对 $\varphi S_j$ 作一致逼近即可得到导数做功的极限。[`ProjectedWork`](../../LengthGrowth/LongChords/ProjectedWork.lean) 中 `power_bound` 控制时钟速度乘上做功的平方，`power_clipped` 证明任意双侧截断后的局部时间积分收敛。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ProjectedWorkAudit`。本组 6 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 286 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ProjectedWorkAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 3529 个声明，其中 2484 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
