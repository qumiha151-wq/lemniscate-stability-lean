# 二重圆能级以内的精确长度增长

[Lean 主定理](OneTurnFlow/Asymptotic.lean) · [核验记录](verification.json) · [自相似分类中的切片估计](../../SolitonClassification/Research/OneTurn/README.zh.md) · [返回长度专题](../../Topics.zh.md#长度增长)

设 $X$ 为光滑的全时闭曲线自由弹性流，法向速度为 $-(k_{ss}+k^3/2)$。令

$$
a=\left|\int k\,ds\right|,\qquad U(t)=L(t)\int k^2\,ds .
$$

**只需在某一时刻 $s\ge0$ 有 $U(s)\le16\pi^2$，且转数非零。** 那么 $a=2\pi$ 或 $4\pi$。从这个时刻起，能量乘积 $U$ 单调不增，且

$$
\lim_{t\to\infty}U(t)=a^2,\qquad
\lim_{t\to\infty}\frac{L(t)}{t^{1/4}}=2^{1/4}a .
$$

两种遍历方向都允许。一次绕行的长度系数为 $2^{1/4}2\pi$，两次绕行的系数为 $2^{1/4}4\pi$。转数为零时不能使用这个结论。

## 衰减有多快

取 $T=L(s)^4/(4(2\pi)^4)$。对所有 $t\ge0$，

$$
0\le U(s+t)-a^2\le\bigl(U(s)-a^2\bigr)
\left(\frac{T}{T+t}\right)^{1/32000}.
$$

指数给出一个可验证的下界，最优衰减速度尚未由此确定。

## 从曲线到演化

1. [统一坐标](OneTurnFlow/Coordinates.lean)把复数表示的弧长曲线写成平面坐标。两套弧长、曲率、弹性力和积分逐一对应。长度项目中的弯曲能量含有 $1/2$，因此 $U$ 对应代码中的 `2 * c.normalizedProduct t`。
2. [切片估计与能量上界](OneTurnFlow/PhysicalGap.lean)在低能区使用[已有的 Nash 估计](../LengthGrowth/ActualFlow/NashPhysicalGap.lean)，在 $36\pi\le U\le16\pi^2$ 的单圈情形使用[统一耗散下界](../../SolitonClassification/SolitonClassification/OneTurn/Uniform.lean)。在 $U=16\pi^2$ 的双圈情形，转角本身已确定能量的下界。
3. [时间比较](OneTurnFlow/PowerLaw.lean)证明 $L(s+t)^4\le64(2\pi)^4(T+t)$，据此直接对加权能量求导。
4. [极限定理](OneTurnFlow/Asymptotic.lean)从任意符合条件的时刻重新起算。能量差趋于零后，用[小振荡下的长度定理](../LengthGrowth/ActualFlow/NashRestart.lean)确定精确系数。

## 独立核验

本目录是长度增长问题的独立 Lake 项目，引用同一仓库的长度增长与自相似分类两个本地证明库。保留目录结构，在这里使用 Lean 4.33.1 运行 `lake build OneTurnFlow`。

新增的 6 个模块均已无警告编译。共涉及 342 个模块，既有依赖按源码、编译对象与直接依赖的 SHA-256 核对后复用。[公理检查](OneTurnFlow/LengthAudit.lean)覆盖新命名空间中的 44 个声明，包括 42 个定理，允许的公理仅有 `propext`、`Classical.choice` 和 `Quot.sound`。
