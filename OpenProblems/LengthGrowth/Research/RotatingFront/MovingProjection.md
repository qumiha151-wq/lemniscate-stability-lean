# 固定空间里的移动区间方程

[主定理 reference_system](../../LengthGrowth/ActualFlow/JoinMain.lean) 从已验证的实际旋转剖面出发，为任意充分长的初始区间给出两个有界实线性外力算子，每个的范数不超过 2。它们把外力分别送入[左右半轴求解器](TimeTrace.md)，使拼接后的各阶分量在移动区间内部满足下述参考方程。这里改变了[研究稿](LogarithmicClosedFlow.md)第 4 节中选取参考线性化的方法。

## 参考算子的选择

设 $D$ 为奇反射四阶图像，$H=L^2(0,\infty;\mathbb C)$。已知半轴的实际线性化为

$$
 A=A_0-\omega\partial_x+K,\qquad
 A_0=-\partial_x^4-\tfrac52\partial_x^2-2,
$$

其中 $K:D\to H$ 紧。令 $L=L_0+\omega t$（$t>0$）。用一个光滑函数 $\chi_L(x)=\chi(x/L)$，它在 $x\le 11L/20$ 时为一，在 $x\ge3L/4$ 时为零，且取值在零与一之间。令 $\zeta_L(x)=\chi_L(4x)$，则它在前八分之一区间为一，在 $L/5$ 以外为零。

选取参考作用

$$
 A_{\mathrm{ref}} u=(A_0-\omega\partial_x)u+\zeta_L Kp.
$$

这里 $p$ 为左半轴解，在 $\zeta_L$ 的支撑上，拼接后的函数和左半轴解从原点到该位置的全部数据相同。实际 $K$ 的积分项只看这个区间。[JoinCore](../../LengthGrowth/ActualFlow/JoinCore.lean) 与 [JoinVolterra](../../LengthGrowth/ActualFlow/JoinVolterra.lean) 给出支撑和单侧积分的消项。形式化定理中 $K$ 直接作用在左半轴分量上，因而求解器还可用于任意满足半轴解算条件的紧算子。

## 紧性直接代替定量尾部计算

对任意 $\delta>0$ 存在 $r$，使得所有 $p\in D$ 同时满足
$\|\mathbf 1_{x>r}Kp\|_H\le\delta\|p\|_D$。这是因为截尾算子在 $H$ 上强收敛到零，在紧集上收敛一致。[JoinCompact](../../LengthGrowth/ActualFlow/JoinCompact.lean) 证明此结论及更一般的紧算子复合命题。

只要 $L_0\ge8r$，就有

$$
 \|(\chi_L-\zeta_L)Kp\|_H\le\delta\|p\|_D .
$$

[JoinGap](../../LengthGrowth/ActualFlow/JoinGap.lean) 完成对时间的积分。这个方法只给趋零结论，它已经足够作线性反演。几何截断本身的残差仍要有足够快的衰减。

## 移动区间只需一个投影

在固定空间 $Y=L^2(\mathbb R_+;H)$ 上定义

$$
 (Rf)(t,x)=\mathbf 1_{x<L(t)}f(t,L(t)-x).
$$

则 $\|R\|\le 1$，$R^2$ 是截回区间的投影。记 $W$ 为乘以 $\chi_L$ 的算子。取 $S$ 为光滑分割乘子，它在 $9L/20$ 之前为一，在 $11L/20$ 之后为零。由支撑关系有精确恒等式

$$
 WS+RWR(I-S)=R^2.
$$

[JoinMirror](../../LengthGrowth/ActualFlow/JoinMirror.lean)、[JoinField](../../LengthGrowth/ActualFlow/JoinField.lean)、[JoinReflect](../../LengthGrowth/ActualFlow/JoinReflect.lean) 与 [JoinPartition](../../LengthGrowth/ActualFlow/JoinPartition.lean) 在真正的 $L^2$ 等价类上证明这些性质。输入任意复外力时只观察其实部，写 $\Pi=R^2\operatorname{Re}$。

## 误差与校正

先把数据 $g$ 拆成 $Sg$ 和 $R(I-S)g$，得到两个加权空间导数向量 $p,u$ 和加权时间导数 $q,v$。空间导数按乘积法则拼接，右侧按 $y=L-x$ 反射。时间导数额外产生 $\omega\partial_y(\chi_L u)$，恰好与物理坐标下的漂移项相消。参见 [JoinSymbol](../../LengthGrowth/ActualFlow/JoinSymbol.lean) 和 [JoinVolterra](../../LengthGrowth/ActualFlow/JoinVolterra.lean)。

拼接后有三项误差。左右各一个截断交换子，另有上面的紧算子尾部。两个交换子各自只含零至三阶空间导数，算子范数为 $O(1/L_0)$。[JoinLeibniz](../../LengthGrowth/ActualFlow/JoinLeibniz.lean)、[JoinCoeff](../../LengthGrowth/ActualFlow/JoinCoeff.lean) 和 [JoinError](../../LengthGrowth/ActualFlow/JoinError.lean) 给出从系数到时空范数的证明。

令 $T$ 表示分割后求解两个半轴问题，$B$ 为三项误差之和。对充分大的 $L_0$，$\|BT\|\le 1/2$。因此先将输入改为 $(I+BT)^{-1}g$ 再分别求解即可。校正仅作用在固定的外力空间，允许误差在移动区间外有任意有界的延拓。[JoinCorrection](../../LengthGrowth/ActualFlow/JoinCorrection.lean) 证明代数恒等式，[JoinLarge](../../LengthGrowth/ActualFlow/JoinLarge.lean) 给出阈值的存在性，[JoinInside](../../LengthGrowth/ActualFlow/JoinInside.lean) 把投影恒等式还原成内部几乎处处成立的分量方程。

## 已证范围

输入 $g$ 代表加权外力。主定理中 $p,q,u,v$ 来自具有实际弱导数和边界条件的半轴求解器。拼接的时间与空间分量按链式法则和乘积公式定义，参考方程对这些分量的实部成立。将它们全部识别为移动区域上的弱导数、比较实际截断曲率方程和参考方程、验证非线性闭合以及重构闭流，还需要分别证明。这个定理本身不宣称已构造闭曲线流。

[本次 Lean 审计记录](MovingProjectionVerification.json)
