# 用弦长控制位置余项

位置误差真正需要控制的是曲线离起点有多远。重复绕行可以使弧长任意大，同时保持这个距离有界。下面的估计适用于任意可积曲率和可积扰动，无需假设曲率接近常数。

## 几何估计

设 $P_k(x)=\int_x^R k$，以终点切向和相反的法向作坐标轴。弧从起点到参数 $x$ 的位移向量写成
$$
X(x)=(C(x),S(x))=\int_0^x(\cos P_k(r),\sin P_k(r))\,dr .
$$
设 $|X(x)|\le B$。位置条件为 $Q(k)=C(R)$，它的一阶变化为 $-\int_0^R S f$。扣除一阶项后的余项记为 $E(f)$。[chord_symmetric](../../LengthGrowth/ActualFlow/ChordSym.lean) 证明了
$$
|E(f)-E(g)|\le \frac B2(\|f\|_1+\|g\|_1)\|f-g\|_1 .
$$
特别地 $|E(f)|\le B\|f\|_1^2/2$。在 Lean 中，区间长度取 $R\ge1$，半径上界可以是任意非负数。这条估计不需要末端是圆弧。

### 一次分部积分

写 $b=P_f$，将原余项的被积函数写为
$$
C'(\cos b-1)-S'(\sin b-b).
$$
对两个坐标同时分部积分。起点 $X(0)=0$，终点 $b(R)=0$，两个边界项都消失，于是
$$
E(f)=-\int_0^R f(x)\,X(x)\cdot(\sin b,\cos b-1)\,dx .
$$
[ChordParts](../../LengthGrowth/ActualFlow/ChordParts.lean) 只用绝对连续性，避免对曲率本身求导。

### 为什么能保留系数二分之一

向量函数 $v(b)=(\sin b,\cos b-1)$ 从零出发且为 $1$-Lipschitz。比较 $f v(P_f)$ 与 $g v(P_g)$ 时，可以先改变外面的系数，也可以先改变里面的相位。将两个界平均，令 $m=|f|+|g|$，$d=|f-g|$，则差的绝对值在乘上弦向量后至多为
$$
\frac B2\big(d(x)P_m(x)+m(x)P_d(x)\big).
$$
这两个积分正好覆盖正方形的两个三角区域，和等于 $(\int d)(\int m)$。详见 [ChordScalar](../../LengthGrowth/ActualFlow/ChordScalar.lean)、[ChordTriangle](../../LengthGrowth/ActualFlow/ChordTriangle.lean) 和 [ChordSym](../../LengthGrowth/ActualFlow/ChordSym.lean)。

## 接到移动区间的求解器

[ChordSensor](../../LengthGrowth/ActualFlow/ChordSensor.lean) 在可积曲率下给出精确的一阶展开。若同时有末半段 $k=1$，就能使用两个显式初始修正。取任意半径上界 $B\ge2$，令 $A$ 为初始迹从数据到 $L^1$ 的估计常数。[disk_initial](../../LengthGrowth/ActualFlow/ChordMain.lean) 在
$$
\sqrt R\,\|g\|+\max(|h_1|,|h_2|)\le(4BA^2)^{-1}
$$
内实现指定的初始转角增量 $h_1$ 和位置增量 $h_2$，这里 $g$ 表示参考方程的外力。

[ChordDisk](../../LengthGrowth/ActualFlow/ChordDisk.lean) 证明若 $\int|k-1|\le D$，则可取 $B=2+D$。由此可将[上一步估计](UniformPosition.md)中的允许半径加倍，并将连续曲率放宽为可积曲率。[disk_closed_initial](../../LengthGrowth/ActualFlow/ChordMain.lean) 给出实际截断剖面的解族。

目前求解的是带非线性几何条件的参考方程，完整的非线性演化仍有待验证。

[Lean 核验记录](ChordEstimateVerification.json) · [初始位置条件](ExactPosition.md)
