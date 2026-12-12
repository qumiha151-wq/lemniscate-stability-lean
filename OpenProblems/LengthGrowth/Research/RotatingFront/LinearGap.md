# 伸缩引起的线性误差

[gap_estimate](../../LengthGrowth/ActualFlow/GapMain.lean) 给出与长度无关的两条估计。沿用[仿射方程](AffineEquation.md)的记号，令 $A=D\mathcal B(U)$，$m=1+b/L$，并写
$$
 T_b u(x)=A[u(\cdot/m)](mx)-A_{\rm ref}u(x),\quad
 E_L(u)=\int_0^L (u^2+u_x^2+u_{xx}^2+u_{xxxx}^2)\,dx,\quad
 d_b=|b|+e^{-L/128}.
$$
对每个满足前沿条件的剖面，存在 $D>0$，对所有 $L\ge1$、$|b|,|c|\le1/2$ 和实值 $C^4$ 函数都有
$$
 \|T_b u\|_2^2\le Dd_b^2 E_L(u),\qquad
 \|T_b u-T_c v\|_2^2\le2D\left(d_b^2 E_L(u-v)+(b-c)^2E_L(v)\right).
$$
这里所有范数在 $[0,L]$ 上计算。无需边界条件。

## 为什么常数不随长度增长

1. [精确分解](../../LengthGrowth/ActualFlow/GapFormula.lean)把远场常系数的伸缩差写为
$$
 -(m^{-4}-1)u^{(4)}-\tfrac52(m^{-2}-1)u''-\omega(m^{-1}-1)u'.
$$
[各系数的变化](../../LengthGrowth/ActualFlow/GapHigh.lean)为 $O(|b-c|/L)$，在 $b=0$ 时这三项全消失。
2. [其余系数和积分核](../../LengthGrowth/ActualFlow/GapRows.lean)有共同的上界 $C d_b e^{-x/16}$。比较两次伸缩时可换为 $C|b-c|e^{-x/16}$。积分核的变量替换含有一个雅可比因子。前沿的指数衰减吸收了伸缩微分产生的空间因子。
3. [积分估计](../../LengthGrowth/ActualFlow/GapIntegral.lean)只用一次柯西不等式处理非局部项，
$$
 \int_0^L e^{-x/8}\left(\int_0^x |u(y)|\,dy\right)^2 dx
 \le \left(\int_0^\infty xe^{-x/8}\,dx\right)\|u\|_2^2=64\|u\|_2^2.
$$
加权平方不等式将五项合并为 $100 E_L(u)$ 的上界。最后利用 $T_b u-T_c v=T_b(u-v)+(T_b-T_c)v$。

这是空间切片估计。推广到弱导数、控制剩余非线性项以及构造全时间解仍需独立证明。

[Lean 核验记录](LinearGapVerification.json) · [移动区间右逆](MovingInverse.md)
