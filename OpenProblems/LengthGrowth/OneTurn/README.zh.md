# 非零转数的长度极限与圆形收敛

[长度定理](OneTurnFlow/Asymptotic.lean) · [形状定理](OneTurnFlow/Shape.lean) · [任意重数](OneTurnFlow/Slice.lean) · [自相似分类中的切片估计](../../SolitonClassification/Research/OneTurn/README.zh.md) · [返回长度专题](../../Topics.zh.md#长度增长)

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

## 曲线怎样趋于圆

写 $S=\int k\,ds$，$a=|S|$。从固定的材料点出发，按弧长取参。令 $x=s_{\rm arc}/L\in[0,1]$，把平面视为复平面。比较

$$
Y_t(x)=\frac{X_t(Lx)}{L},\qquad
R_t(x)=-\frac{i}{S}T_t(0)e^{iSx}.
$$

这里 $T_t(0)$ 是起点处的单位切向。$R_t$ 是以原点为圆心、半径 $1/a$ 的圆，起点相位由 $T_t(0)$ 决定。无需平移曲线。

[形状定理](OneTurnFlow/Shape.lean)证明 $Y_t-R_t$ 和它的一阶导数在整个区间上一致趋于零，二阶导数在 $L^2$ 中趋于零。弧长质心 $C$ 同时满足 $|C|/L\to0$。结论容许圆的起点相位随时间改变。

这一部分有更一般的入口。记 $V=U-S^2$，只要 $V(t)\to0$ 即可。对任意非零转数 $n=S/(2\pi)$，只要某一时刻满足

$$
V\le 8\pi+12\sqrt{1+16n^2},
$$

[任意重数定理](OneTurnFlow/Slice.lean)就给出同一种收敛。一次绕行可用上面的 $16\pi^2$ 能级放宽限制。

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

## 几何估计的关键

- [切向和位置](OneTurnFlow/Frame.lean)由同一个量控制。随弧长转动坐标后，切向的导数只剩曲率偏差。另一方面，$S(X-C)+LN$ 的均值为零，导数为 $(S-Lk)T$。因此
  $$
  \|Y_t'-R_t'\|_\infty\le\sqrt V,\qquad \|Y_t-R_t\|_\infty\le |C|/L+2\sqrt V/a .
  $$
- [二阶导数](OneTurnFlow/BendingError.lean)满足 $\int_0^1 |Y_t''-R_t''|^2\,dx\le(2+2S^2)V$。
- [质心速度](OneTurnFlow/MaterialCenter.lean)来自材料坐标中的积分求导。[应力的周期性](OneTurnFlow/Flux.lean)给出 $\int FN\,ds=0$，其中 $F=k_{ss}+k^3/2$。借此可以改写质心速度，使圆上的主项消失。每个直角坐标 $C_j$ 都满足 $L|C_j'|^2\le4V\int F^2\,ds$。
- 取 $E=\frac12\int k^2\,ds$。[能量比较](OneTurnFlow/SpeedBound.lean)给出 $|C_j'|\le U\sqrt V\,(1/E)'$。由于 $1/E\le L$ 且 $L\to\infty$，[时间积分](OneTurnFlow/Recenter.lean)得到 $|C|/L\to0$。

## 独立核验

本目录是长度增长问题的独立 Lake 项目，引用同一仓库的长度增长与自相似分类两个本地证明库。保留目录结构，在这里使用 Lean 4.33.1 运行 `lake build OneTurnFlow`。

- [长度核验](verification.json)包含首批 6 个模块，含当时的聚合入口。
- [形状核验](shape-verification.json)覆盖 12 个新增模块和更新后的聚合入口。全部无警告编译，含依赖共 354 个模块。既有依赖按源码、编译对象与直接依赖的 SHA-256 核对后复用。
- [公理检查](OneTurnFlow/ShapeAudit.lean)覆盖当前命名空间中的 171 个声明，包括 148 个定理。只允许 propext、Classical.choice 和 Quot.sound。
