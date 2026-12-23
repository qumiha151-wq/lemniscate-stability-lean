# 从任意正厚度解直接提取公共质量主项

[`same_pair`、`density_split` 和 `stream_split`](../../Migration/Carrier/MovingDensity/CommonMass.lean) 给出第 3 节低频构造的一种简化。这里比较[固定厚度逆算子](../Density/README.zh.md)的解，暂不对时间频率进行合成。

## 两个与厚度无关的量

记 $s=\sin q$、$c=\cos q$、$z=y'$、$M=s^2+d^2c^2$。沿用第 2 节消去标量模态后的 $p_0,R_0$，满足
$$
 p_0'=R_0-P,\qquad R_0'=\omega p_0-(dcG+J).
$$
频率相同且 $P,dcG+J$ 相同的两组周期解，作差后满足齐次常系数系统。对该差使用已验证的一阶估计，得到两个量完全相同。特别地，取 $G=0$ 时，只需保持 $J,P$ 不变。

## 直接提取零厚度系统

写 $w=c^2-s^2$，定义
$$
 a_0=-\frac{\omega+4}{2}R_0(0),\quad
 H_0=-R_0+wR_0(0),\quad
 V_0=-p_0+sc R_0(0),\quad f_0=H_0-s^2a_0 .
$$
则
$$
 f_0(0)=0,\qquad f_0'=\omega V_0+dcG+J,\qquad V_0'=H_0+P.
$$
这些周期解可从任意一个正厚度解读出，省去了在 $d=0$ 另做边值问题的步骤。

## 剩余项精确含有一个厚度因子

令 $B=z(0)+da$，由转弯点关系和标量模态等式得到
$$
 Mb+2dc z=H_0+d(cz-sy+wB),\qquad
 I/\omega=V_0+d(cy+scB).
$$
第二式括号内的空间导数恰是第一式括号内的项。两式对所有频率成立，没有对 $d$ 作泰勒展开。

## 接续证明

[两种厚度之间的统一误差](../ThicknessComparison/README.zh.md)证明只含最大厚度的质量与通量差界，允许两个厚度之比任意大。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingDensity.CommonMassAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 25 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingDensity/CommonMassAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingDensity` 中 27 个声明，其中 17 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
