# 一个弧长积分怎样控制整条曲线

仅靠重心越线无法排除一小段曲线仍在原侧。对任意 $C^1$ 正则闭曲线 $X$，取单位方向 $v$ 和高度 $H$。记 $h(z)=\operatorname{Re}(\overline v z)$，$q=(H-h(X))_+$，$L$ 为总长度。令

$$
 I=\int_X q\,ds .
$$

[`Penalty.depth_bound`](../../PenalizedMigration/Carrier/HalfPlaneTest.lean)证明了逐点不等式

$$
 q(x)^2 \le I+(I/L)^2 .
$$

因此只要右端小于 $a^2$ 且 $a>0$，整条曲线的投影都严格大于 $H-a$。曲线允许自交。

## 为什么没有丢掉很短的越界弧

对闭曲线上任意两点，连接它们的两段弧都要承担同样大小的函数值变化。故周期函数的最大变化量至多是[总变差的一半](../../PenalizedMigration/Carrier/PeriodicVariationCost.lean)。应用于 $q^2$，导数绝对值不超过 $2q$（按弧长计算），得到

$$
 q(y)^2-q(x)^2 \le I .
$$

总有一点满足 $q(x)\le I/L$。两式合用即可。[正部平方的求导](../../PenalizedMigration/Carrier/ClippedHeight.lean)通过对连续正部函数积分完成，在恰好达到高度 $H$ 的点也成立。

## 有界连续的测试函数

只需测量 $q_a=\min(q,a)$ 的积分 $I_a$。若

$$
 I_a+(I_a/L)^2 < a^2 ,
$$

则仍有 $\min h(X)>H-a$。[证明](../../PenalizedMigration/Carrier/BoundedHalfPlane.lean)将 $q^2$ 换成函数 $P(q)=q^2-(q-a)_+^2$。它在 $q<a$ 时等于 $q^2$，在 $q\ge a$ 时至少为 $a^2$，且 $P'(q)=2q_a$。全过程只用一个周期，积分按弧长计算，曲线参数没有配对要求。

## 从弱收敛到精确的最低投影

设系数向零趋近时，终止曲线的弧长测度对所有有界连续函数的积分收敛到正则曲线 $Y$ 上的相应积分。[`Penalty.Weak.minimum`](../../PenalizedMigration/Carrier/ProjectedMinimum.lean)证明

$$
 \min h(X_\gamma)\longrightarrow \min h(Y).
$$

用常数函数 $1$ 得到长度收敛，再用上面的有界测试排除过低的点。反方向上，对高于 $Y$ 最低点的任一高度，截断缺口在一段正长度的弧上严格为正，故逼近曲线也必须到达这个高度以下。

[`Penalty.weak_migration`](../../PenalizedMigration/Carrier/WeakMigration.lean)把这个结论接到[系数区间的缩放](../UniformPenaltyScaling/README.zh.md)。给定初始无自交的严格自由流例子，若小系数流存在且其终止弧长测度满足上述弱收敛，就能推出一个有界系数区间共用初始曲线、时间和分隔线。也可直接使用[单个积分判据](../../PenalizedMigration/Carrier/IntegralMargin.lean)。这里没有假设终止图像逐点收敛，也没有从方程中推出小系数解的存在或弱收敛。

## 接续证明

[固定转数的频谱扰动](../WindingFlow/README.zh.md)用一个常数模分离切线角的线性项与周期余项。

## 复核

在 [PenalizedMigration](../../) 运行 `lake build PenalizedMigration.Carrier.WeakTerminalAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 677 个模块，已有依赖按源码和编译对象的哈希核对后复用。[公理检查](../../PenalizedMigration/Carrier/WeakTerminalAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Gap.Penalty` 中 110 个声明，其中 89 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
