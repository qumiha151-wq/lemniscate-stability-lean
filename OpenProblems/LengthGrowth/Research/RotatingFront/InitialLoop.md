# 从精确的初始位置条件到一条闭曲线

[initial_family](../../LengthGrowth/ActualFlow/LoopMain.lean) 证明，对于充分大的初始弧长 $R$，移动区间参考方程的解族可以在初始时刻重构出实际的闭曲线。结论包含零外力，也包含 $\sqrt R\,\|g\|\le \rho/2$ 的每个外力。这里 $\rho>0$ 与 $R$ 无关。所用初始曲率来自[同一个解族](ChordEstimate.md)的初始迹。

## 几何上的充要条件

取任意区间可积的曲率 $k$，定义
$$
\theta(x)=-\int_x^R k,\qquad Q=\int_0^R\cos\theta .
$$
此处坐标已经旋转到末端切向为正实轴。先令 $a(x)=\theta(x)$ 于 $[0,R]$，在 $[R,2R]$ 上令 $a(x)=-\theta(2R-x)$。再令 $g(x)=a(x)$ 于 $[0,2R]$，在 $[2R,4R]$ 上令 $g(x)=a(4R-x)$。由于 $\theta(R)=0$，切角在接缝处连续，且 $g(4R)=g(0)$。将其延拓成实值周期函数后，总转角为零。

正弦的两段积分相消，余弦的两段积分相等。第二次反射将结果加倍。因此
$$
 \int_0^{4R}(\cos g,\sin g)\,dx=(4Q,0).
$$
[closure_criterion](../../LengthGrowth/ActualFlow/LoopInitial.lean) 证明，对于这种反射拼接，位置以 $4R$ 为周期当且仅当 $Q=0$。不要求第一段的总转角是 $\pi$ 的整数倍。

## 曲线的正则性

令 $X(x)=\int_0^x(\cos g,\sin g)$。[LoopCurve](../../LengthGrowth/ActualFlow/LoopCurve.lean) 与 [LoopInitial](../../LengthGrowth/ActualFlow/LoopInitial.lean) 证明 $X$ 全局 $C^1$，处处速度为一，单个给定周期的长度为 $4R$，并且在第一段内 $g'=k$ 几乎处处成立。[LoopExtend](../../LengthGrowth/ActualFlow/LoopExtend.lean) 将闭区间首尾识别，[LoopMirror](../../LengthGrowth/ActualFlow/LoopMirror.lean) 和 [LoopAngle](../../LengthGrowth/ActualFlow/LoopAngle.lean) 分别处理反射和积分。

这给出零转数的初始浸入，允许自交。这里的 $4R$ 是一个周期，没有断言它是最小正周期。参考方程的非线性几何条件已处理，仍需构造原曲率方程的解并验证其后续光滑演化，才能推出长度增长结论。

[Lean 核验记录](InitialLoopVerification.json) · [几何估计](ChordEstimate.md) · [闭流研究稿](LogarithmicClosedFlow.md)
