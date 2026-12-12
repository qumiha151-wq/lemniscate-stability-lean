# 用通量恒等式保持位置闭合

[ArcBalance.conserved](../../LengthGrowth/ActualFlow/FluxMain.lean) 证明，满足下述平衡方程的演化具有不变量
$$
 e^{T/2}Q(T)=Q(0).
$$
时间是归一化时间。$Q$ 是四分之一弧的位移在末端切向上的投影。这个公式让我们在证明高阶光滑性之前就能处理几何闭合。

## 把移动区间固定在单位区间上

记四分之一弧长为 $\ell$，$d=\ell'$，令 $s=\ell z$，并取
$$
 v(t,z)=k(t,\ell z),\qquad
 \theta(t,z)=-\int_{\ell z}^{\ell} k(t,s)\,ds,\qquad h=\theta_t.
$$
[FluxPosition](../../LengthGrowth/ActualFlow/FluxPosition.lean) 给出 $Q=\ell\int_0^1\cos\theta\,dz$。
对于[闭流研究稿](LogarithmicClosedFlow.md)的曲率系统，力和相对切向速度应取
$$
 F=(k_{ss}+k^3/2)(t,\ell z),\qquad B=G(t,\ell z)-zG(t,\ell).
$$
本阶段的形式化定理直接从一阶平衡方程出发
$$
 \theta_z=\ell v,\qquad B_z=\ell/2+d-\ell vF,\qquad F_z=\ell(vB-h),
$$
以及 $B(t,0)=B(t,1)=F(t,0)=\theta(t,1)=0$。前两项边界条件来自相对速度的选取，第三项是奇反射端的条件，第四项来自切角定义。

## 一行消去曲率项

对沿末端切向的通量求导，乘积求导产生的两组曲率项分别抵消，留下
$$
 \partial_z(B\cos\theta+F\sin\theta)
   =(\ell/2+d)\cos\theta-\ell h\sin\theta
   =e^{-t/2}\partial_t(e^{t/2}\ell\cos\theta).
$$
沿空间积分，通量的两个端值都为零。再沿时间积分即得结论。这里没有除以曲率或端点投影，因此经过拐点或投影为零都没有问题。

[FluxSlice](../../LengthGrowth/ActualFlow/FluxSlice.lean) 和 [FluxClock](../../LengthGrowth/ActualFlow/FluxClock.lean) 分别用绝对连续函数的微积分基本定理处理空间和时间。[FluxTime](../../LengthGrowth/ActualFlow/FluxTime.lean) 处理积分交换。[Balance](../../LengthGrowth/ActualFlow/FluxBalance.lean) 要求长度在时间上绝对连续，切角在几乎每条相应的坐标线上绝对连续，$B,F$ 在几乎每个时刻对空间绝对连续，平衡方程几乎处处成立，并且上式中的加权时间导数在时空矩形上可积。应用于曲率时，还要求初始曲率可积且初始四分之一弧长至少为一。

## 对前一步构造的意义

[Response.propagate](../../LengthGrowth/ActualFlow/FluxMain.lean) 适用于从[已核验的初始迹](InitialLoop.md)出发的演化。若平衡方程成立，末时刻曲率可积且四分之一弧长仍至少为一，则末时刻存在一条周期为 $4\ell(T)$ 的单位速度 $C^1$ 闭浸入，且第一段具有指定曲率。

这是条件定理。仍须从原非线性曲率方程构造满足所列条件的解，并证明不同时间切片组成所要求的光滑弹性流。单独的闭合不变量不能证明长期长度增长。

[Lean 核验记录](ClosureFluxVerification.json) · [初始闭曲线](InitialLoop.md) · [弦长估计](ChordEstimate.md)
