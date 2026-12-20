# 旋转剖面恰有三个简单零点

[`three_simple`](../../LengthGrowth/Inflections/ThreeCrossings.lean)构造一条满足原旋转方程、频率范围和指数尾部条件的剖面 $k$。存在 $0<s_*<48$，其全部零点为 $-s_*,0,s_*$。原点导数为负，两侧零点导数为正。

## 一条不等式足以计数

用[单区间剖面](../Barrier/README.zh.md)原有的参数 $t\in[0,\pi]$，令 $x=\cos(\pi-t)$，弧长为 $s=16+24x+8x^2$。取

$$a(x)=\frac{14056182+15820317x}{4194304}.$$

这个权重随弧长增加。另取一个余弦多项式 $b$。[精确估计](../../LengthGrowth/Inflections/ProfileSeparation.lean)给出

$$a(x)k'(s)+b(x)k(s)>1/4\quad(0\le s\le48),\qquad k(s)>1/2\quad(s\ge48).$$

在零点处，导数的符号由 $a$ 决定。从原点开始，曲率先变负。之后第一次回到零点时导数必须为正。再有零点就需要一次反向穿越，与 $a$ 的单调性矛盾。[单侧计数证明](../../LengthGrowth/Inflections/SingleCrossing.lean)对可微函数都成立。对原剖面用奇对称即可。

## 新增的有限计算

[两组权重](../../LengthGrowth/Inflections/Separator.lean)采用 2 个和 92 个整数。选取 $a$ 时用两个近似零点处的导数倒数作线性插值，再对 $(1-ak')/k$ 作余弦近似来选 $b$。[生成脚本](weights.py)只用于找候选值。

Lean 对原近似剖面的整数系数作[一个平方和检查](../../LengthGrowth/Inflections/SeparationBound.lean)，给出整个区间的下界 $1/2$。[传递误差](../../LengthGrowth/Inflections/ExactSeparation.lean)后仍有 $1/4$ 的余量。该检查复用原剖面的存在性证明。

[`Clear.stable`](../../LengthGrowth/Inflections/StableQuarter.lean)还允许扰动。设 $L\ge48$，可微函数 $f$ 在原点为零，$|f-k|\le1/100$ 在 $[0,L]$ 上成立，$|f'-k'|\le1/100$ 只需在 $[0,48]$ 上成立。则 $f$ 在正半段仍恰有一个零点，且两个零点都是简单的。

## 接续证明

[无对称假设的稳定性](../TwoSides/README.zh.md)允许中心零点移动，并给出明确的导数下界。

[四分之一弧上的演化](../QuarterZeros/README.zh.md)把刚才的扰动界应用于实际非线性解。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.Inflections.ProfileZerosAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 243 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/Inflections/ProfileZerosAudit.lean)覆盖本次导入的 `LengthGrowth.Inflections` 中 49 个声明，其中 32 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
