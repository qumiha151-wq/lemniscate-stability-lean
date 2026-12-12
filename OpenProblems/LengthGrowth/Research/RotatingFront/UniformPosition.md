# 消去初始位置余项中的弧长因子

[uniform_remainder](../../LengthGrowth/ActualFlow/WaveBound.lean) 将[初始位置修正](ExactPosition.md)中余项差的系数 $R$ 改成 $2+D$，其中 $D$ 是曲率与一的积分偏差上界。对保持转角的修正，[common_turn](../../LengthGrowth/ActualFlow/WaveExact.lean) 进一步将系数改成 $1+D$。这一步可以只用一次分部积分。

## 一个原函数恒等式

设 $P_f(x)=\int_x^R f$，$a=P_k$，$b=P_f$。记
$$
C(a,b)=\cos(a+b)-\cos a+b\sin a,\quad
S(a,b)=\sin(a+b)-\sin a-b\cos a.
$$
位置余项为 $E(f)=\int_0^R C(a,b)$。绝对值直接放到积分内部会损失一个长度因子。利用 $a'=-k$ 和 $b'=-f$，得到
$$
\frac{d}{dx}S(a,b)=-k C(a,b)-f\,[\cos(a+b)-\cos a].
$$
因此
$$
 E(f)=S(a(0),b(0))+\int_0^R
 \left((1-k)C(a,b)-f\,[\cos(a+b)-\cos a]\right)dx.
$$
[WaveAc](../../LengthGrowth/ActualFlow/WaveAc.lean) 和 [WavePrimitive](../../LengthGrowth/ActualFlow/WavePrimitive.lean) 用绝对连续函数的微积分基本定理验证该式。扰动 $f$ 只需可积。

## 统一的小量范围

令 $X=\|f\|_1$，$Y=\|j\|_1$，$Z=\|f-j\|_1$。端点项作差至多为 $(X+Y)Z$。第一个积分作差至多为 $D(X+Y)Z$，第二个至多为 $ZX+YZ$。所以
$$
 |E(f)-E(j)|\le(2+D)(X+Y)Z.
$$
若两次转角增量相同，端点项直接相消。以上估计不要求扰动足够小。

[uniform_initial](../../LengthGrowth/ActualFlow/WaveMain.lean) 将这个估计用于联合求解器。如果初始迹的 $L^1$ 估计常数为 $A$，则允许的数据范围为
$$
 \sqrt R\,\|g\|+\max(|h_1|,|h_2|)\le\frac{1}{8(2+D)A^2}.
$$
这个加权半径与 $R$ 无关。对实际截断的旋转剖面，[uniform_closed_initial](../../LengthGrowth/ActualFlow/WaveMain.lean) 允许外力范数为常数乘 $R^{-1/2}$，先前直接估计允许的范围是常数乘 $R^{-3/2}$。为复用已有定义，代码把半径参数写成 $R\rho$，[uniform_force](../../LengthGrowth/ActualFlow/WaveExact.lean) 给出对应的简化公式。

这个改进解决参考演化中初始位置与转角约束的估计。完整的非线性曲率演化和光滑闭曲线重构仍需另证。

[Lean 核验记录](UniformPositionVerification.json) · [前一步的位置修正](ExactPosition.md)
