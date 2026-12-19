# 直径链的周期旋转、奇偶性和总变差

[支撑周期与闭合周期](../../SolitonClassification/Limits/RotationLimit.lean) · [一般求和公式](../../SolitonClassification/Limits/CyclicVariation.lean) · [穿越规则](../Chain/README.zh.md) · [核验记录](verification.json)

沿一列高应力曲线，设归一化位置和应力收敛到直径型极限 $(Y,W)$，在时刻 $0$ 取应力峰值。设所选支撑周期的慢长度 $u_n$ 趋于有限值 $L$。[支撑周期](../../SolitonClassification/Limits/SupportRotation.lean)要求曲率、曲率导数和两个支撑坐标重复，允许位置和切向量同时旋转。闭合周期还要求位置和切向量都返回原值。

## 旋转由应力方向决定

$L>0$。若 $z_n$ 是经过一个支撑周期后的单位复旋转因子，则

$$
z_n\longrightarrow z=\frac{W(L)}{W(0)},\qquad
Y(x+L)=zY(x),\qquad W(x+L)=zW(x).
$$

这是因为切向量之比沿弧长不变，位置和应力也按同一个因子旋转。峰值处 $|W(0)|=1$，所以[旋转因子直接收敛](../../SolitonClassification/Limits/RotationLimit.lean)，无需再抽取子列。

若 $[0,L]$ 内没有 $Y=W=0$ 的时刻，令 $m$ 为 $[0,L)$ 内经过原点的次数。次数有限，[相邻方向交替](../../SolitonClassification/Limits/FiniteVisits.lean)，因此

$$
z=(-1)^m,\qquad
\operatorname{Var}_{[0,L]}H=D\sum_{j=1}^{m}|r_{j+1}-r_j|,
\qquad r_{m+1}=r_1 .
$$

这里 $H=\sqrt{|Y|^2+D^2|W|}$，$r_j=\sqrt{|W(c_j)|}$，$c_j$ 为穿越中心时刻。**闭合周期的穿越次数必为偶数**。这一奇偶结论需要上述非同时归零条件。

## 允许同时归零与无限次穿越

取所有满足 $0\le a<b\le L$、$Y(a)=Y(b)=0$ 且内部没有其他原点的开区间 $(a,b)$。这些[互不相交的区间](../../SolitonClassification/Limits/OriginGaps.lean)至多可数，并且

$$
\operatorname{Var}_{[0,L]}H
=D\sum_{(a,b)}\left|\sqrt{|W(b)|}-\sqrt{|W(a)|}\right|.
$$

[单段公式](../../SolitonClassification/Limits/OriginContacts.lean)自动给同时归零的端点赋半径零。[级数收敛及等式](../../SolitonClassification/Limits/AllGaps.lean)来自径向运动时间的可数可加性。它也适用于两个任意原点时刻之间的弧段。

这些结论可与[时长、相位和能量求和](../Duration/README.zh.md)及[实际曲线拐点数公式](../Inflections/README.zh.md)配合使用。具体哪些直径链可以由原方程实现，仍需证明。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Limits.CycleAudit`。本组 11 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 305 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Limits/CycleAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits` 中 856 个声明，其中 665 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
