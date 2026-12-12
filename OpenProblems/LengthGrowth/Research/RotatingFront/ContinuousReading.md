# 从弱解的连续迹恢复曲率扰动

[Response.read_all](../../LengthGrowth/ActualFlow/ReadLow.lean) 与 [Response.end_path](../../LengthGrowth/ActualFlow/ReadPath.lean) 将[移动区间求解器](MovingInverse.md)的输出转换为[长度消元](LengthElimination.md)所需的连续扰动，同时保留两项初始校正。这里取 $L=R+\omega t$，$R\ge1$，$t\ge0$ 和 $0<\eta\le1/8$。

## 从两端分别积分

连续时间迹 $U(t)$ 是三个平方可积函数类。它们分别记录加权的函数值、一阶和二阶空间导数。令 $f=U_2(t)$。对于 $0\le x\le L$，定义
$$
 V(t,x)=-\int_x^L \operatorname{Re} f(y)\,dy,\qquad
 W(t,x)=\int_0^x V(t,y)\,dy .
$$
这样 $W(t,0)=0$、$V(t,L)=0$、$W_x=V$。这两个原函数无需对平方可积函数类选取点值。[ReadPrimitive](../../LengthGrowth/ActualFlow/ReadPrimitive.lean) 用柯西不等式证明原函数对积分上限和输入类联合连续。[ReadPair](../../LengthGrowth/ActualFlow/ReadPair.lean) 给出扩展到整个实轴的公式，在右端也有通常意义下的导数。

[ReadBase](../../LengthGrowth/ActualFlow/ReadBase.lean) 先从弱解的空间积分恒等式得到几乎所有时间的代表关系。为覆盖初始时刻，固定任意 $r\ge0$，再对 $[0,\min(r,L(t))]$ 积分。两边都是时间的连续函数，故等式延伸到每个非负时间。再对 $r$ 微分便得
$$
 W(t,\cdot)=\operatorname{Re} U_0(t),\qquad
 V(t,\cdot)=\operatorname{Re} U_1(t)
$$
在每个时间切片上空间几乎处处成立。[ReadEvery](../../LengthGrowth/ActualFlow/ReadEvery.lean) 的论证适用于一般连续移动区间。

## 实际校正后的扰动

去掉时间权重，加入[两个移动校正函数](../../LengthGrowth/ActualFlow/ReadMode.lean)后，所得 $u,u_x$ 联合连续，满足左端值零和右端斜率零。对满足求解器小量条件的外力 $g$，令
$$
 A=4K(1+M+(1+|C|)N),\qquad
 P=A\left(\|g\|+\frac{|Q(k)|}{\sqrt R}\right),
$$
其中 $K$ 是响应常数，$M,N$ 是两个模式的界，$C$ 是圆弧观测常数，$Q(k)$ 是基底的初始位置偏差。利用移动校正函数的支集长度至多为 $R$，[ReadBound](../../LengthGrowth/ActualFlow/ReadBound.lean) 得到
$$
 \|u(t)\|_2+\|u_x(t)\|_2\le Pe^{-\eta t}.
$$
两组外力的差有相同估计，右侧的 $P$ 换成 $A\|g-j\|$。由端点条件对 $(u^2)'$ 积分，可得 $|u(t,x)|\le\|u(t)\|_2+\|u_x(t)\|_2$，无额外长度因子。于是 $P\le1$ 足以产生长度映射所需的路径；应用长度方程的解定理还要求 $\sqrt R P\le r_\eta$。

[Response.path_initial](../../LengthGrowth/ActualFlow/ReadInitial.lean) 进一步证明实际初始曲率 $K_R+u(0,\cdot)$ 为 $C^1$，保留总转角，满足精确位置条件，并由此构造闭曲线。这里尚未证明曲率方程的非线性不动点存在。

[Lean 核验记录](ContinuousReadingVerification.json) · [第一次修正](FirstCorrection.md) · [闭合的几何条件](InitialLoop.md)
