# 长度速度对扰动和伸缩的联合估计

[主定理 lengthRate_mixed](../../LengthGrowth/ActualFlow/ScaleEndMixed.lean) 用一阶空间数据控制[仿射方程](AffineEquation.md)中的长度方程。下面记 $r(b,u)=-G[k](L+b)-\omega$，其中 $k(s)=K_{L+b}(s)+u(s/m)$，$m=1+b/L$。所有范数都在 $[0,L]$ 上计算。

设 $L\ge2$、$|b|,|c|\le1/2$。扰动 $u,w$ 连续，几乎处处有平方可积的导数 $v,z$，右端斜率为零，且 $|u|,|w|\le1$。设
$$
 H(w,z)=(\sqrt L+\|z\|_2)(\|w\|_2+\|z\|_2),\quad
 D=(\sqrt L+\|v\|_2+\|z\|_2)(\|u-w\|_2+\|v-z\|_2).
$$
同一前沿的所有长度和扰动共用三个正常数，使
$$
 |r(b,u)-r(c,w)|\le A D+
 \left(B e^{-L/128}+\frac C L H(w,z)\right)|b-c|.
$$
因此只要扰动较小，长度变化引起的反馈也较小。若保持扰动为零，长度的影响按指数衰减。

## 三个步骤

1. 固定伸缩时，[ScaleEndMain](../../LengthGrowth/ActualFlow/ScaleEndMain.lean) 直接估计两条扰动的端点速度差。[ScaleEndSigned](../../LengthGrowth/ActualFlow/ScaleEndSigned.lean) 另证了纯非线性余项的差可以去掉 $\sqrt L$，把第一因子换成四个函数的范数之和。
2. 比较两个截断前沿时，利用尾部曲率已恒等于一，把两个积分延长到同一右端。分部积分把 $(K')^2-(J')^2$ 的积分换成 $-(K-J)(K''+J'')$ 的积分，边界项为零。于是只需 $K-J$ 的指数估计。[ScaleEndChange](../../LengthGrowth/ActualFlow/ScaleEndChange.lean) 保留了指数小的 Lipschitz 常数。
3. [ScaleEndRows](../../LengthGrowth/ActualFlow/ScaleEndRows.lean) 利用 $\zeta_{L+b}(mx)=\zeta_L(x)$。[ScaleEndRatio](../../LengthGrowth/ActualFlow/ScaleEndRatio.lean) 在均值定理中保留 $|m_b-m_c|=|b-c|/L$，再用 $xe^{-x/16}\le16$。这样得到曲率及其一阶导数的统一伸缩差估计。[ScaleEndPoly](../../LengthGrowth/ActualFlow/ScaleEndPoly.lean) 将被积函数之差控制为常数乘 $|b-c|(|w|+|z|+z^2)/L$，[ScaleEndPair](../../LengthGrowth/ActualFlow/ScaleEndPair.lean) 用柯西不等式完成积分。

这是单个时刻的估计。长度方程随时间的可解性、曲率与长度的耦合、正时间正则性是不同的步骤。

[Lean 核验记录](EndpointEstimatesVerification.json) · [第一次修正](FirstCorrection.md) · [伸缩误差](LinearGap.md)
