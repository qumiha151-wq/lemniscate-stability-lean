# 从实线剖面到平面弹性流

[主定理](../../LengthGrowth/ActualFlow/ShortImmersion.lean) 从已经无条件证明的[剖面定理](BalancedFront.md)出发，得到一条全时存在的旋转膨胀曲线。其像有界，参数沿整条实轴变化，弧长无穷。每个时刻都恰有三个简单拐点。Lean 也证明它没有正周期。这个构造给出后续闭曲线论证中的局部模型，闭曲线的长期长度结论仍需另外证明。

## 重建只需一次积分

把平面写成复数，记
$$
 T(s)=\exp\left(i\int_0^s k(u)\,du\right),\qquad
 D=\tfrac12-i\omega,\qquad X=D^{-1}(G-iF)T.
$$
利用 $T'=ikT$ 和剖面方程，有 $((G-iF)T)'=DT$，所以 $X'=T$。这同时确定了曲线的位置和转动中心。$T$ 为偶函数，$X$ 为奇函数。在正端 $X+iT$ 指数衰减，在负端 $X-iT$ 指数衰减。因此曲线的两端都逼近单位圆，绕行方向相反。

## 直接计算法向速度

设 $\lambda=(1+2t)^{1/4}$，$\tau=\frac12\log(1+2t)$，定义
$$
 \gamma(t,s)=\lambda e^{-i\omega\tau}X(s).
$$
对实际位置求导得到速度因子 $|\gamma_s|=\lambda$、单位切向量 $T_t=e^{-i\omega\tau}T$ 和曲率 $k/\lambda$。每求一次弧长导数就再除以 $\lambda$，因而弹性力是 $F/\lambda^3$。时间导数满足
$$
 \partial_t\gamma=\lambda^{-3}(G T_t-F iT_t).
$$
法向分量正好是负弹性力。若要跟踪只沿法向移动的材料点，在对数时间内求解 $ds/d\tau=-G(s)$ 即可。$G$ 及其导数有界，解全时存在且唯一，每个时刻都给出严格递增的满射。将材料点轨道代入上式，两个切向项抵消。定理在光滑的原坐标下计算法向量和弹性力，另行证明材料轨道的导数。

## 平衡律

令 $Q=X\cdot T$。在 $[0,S]$ 上积分并令 $S\to\infty$，得到
$$
 \int QF=-\tfrac12,\qquad
 \int (F^2-k^2/4)=-\omega/2,\qquad
 \int (kF-1/2)=\omega.
$$
第三式直接对 $-G$ 积分，第二式由它和已知的超额积分恒等式相加得到。第一式只需对 $Qp-(X\cdot iT)k^2/2-k$ 求导。这样可以把整个无穷区间上的积分化为端点运算。

## Lean proof map

The theorem `LengthGrowth.RotatingFront.exists_rotating_immersion` takes no hypotheses. It supplies a smooth immersion of the line for each nonnegative time. The curve has no positive period, and its image has a finite bound at each fixed time.

- [ShortCurve](../../LengthGrowth/ActualFlow/ShortCurve.lean) reconstructs the position. [ShortCircleEnds](../../LengthGrowth/ActualFlow/ShortCircleEnds.lean) proves the exponential approach to the two circular ends.
- [ShortVelocity](../../LengthGrowth/ActualFlow/ShortVelocity.lean) computes the normal law from the intrinsic derivatives in [IntrinsicCurve](../../LengthGrowth/ActualFlow/IntrinsicCurve.lean). [ShortGeometry](../../LengthGrowth/ActualFlow/ShortGeometry.lean) gives joint smoothness in the regular chart and excludes periodicity.
- [ShortLabels](../../LengthGrowth/ActualFlow/ShortLabels.lean) proves existence, order preservation and surjectivity of the material labels. [ShortPhysical](../../LengthGrowth/ActualFlow/ShortPhysical.lean) proves cancellation of the tangential velocity.
- [ShortPowers](../../LengthGrowth/ActualFlow/ShortPowers.lean) and [ShortSmooth](../../LengthGrowth/ActualFlow/ShortSmooth.lean) supply the three half-line limits and the identification of the geometric projections.
- [Verification record](RotatingImmersionVerification.json) includes the dependency and source hashes and the audit of the length-growth project.

The moving-interval problem in [Part II](LogarithmicClosedFlow.md) and [Part III](AllTurning.md) is a distinct step. In particular this theorem does not assert the existence of a closed counterexample.
