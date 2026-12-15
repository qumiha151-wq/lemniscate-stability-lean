# 用低次乘法检查转角方程

[Lean 定理](../../../Migration/RibbonFinal.lean) · [单段检测](../../../Migration/RibbonLocal.lean) · [空间误差](../../../Migration/RibbonSlice.lean) · [公理审计](RibbonVerification.json)

[网格](Grid.zh.md)已经固定。转角方程含一个原函数和五次乘积。以下分解只需对几个次数较低的乘积作精确检验。导数和积分在这里均指空间变量，局部时间仍记作 $s$。

## 两个可以舍入的中间量

写 $v=f_x,w=f_{xx},W=w^2-v^4/2$。取实函数 $B$ 近似 $v^2$，取均值为零的周期函数 $P$ 近似 $DW$，另取标量 $m$ 近似 $\langle W\rangle$。只需检查

$$
 |v^2-B|\le j,\qquad |2vw-B_x|\le d,\qquad
 |w^2-B^2/2-m-P_x|\le h .
$$

若 $|v|\le K$，定义 $\Delta=h+j(2K^2+j)/2$。则
$$
 |W-m-P_x|\le\Delta,\quad
 |\langle W\rangle-m|\le\Delta,\quad
 |DW-P|\le16\Delta .
$$

前两式由平方差和周期积分得到。第三式来自零均值和原函数的振幅估计，见[原函数定理](../../../Migration/RibbonPrimitive.lean)。因此 $2\int w^2-2\pi m+2\pi\Delta\le50K^3$ 就能控制所需的应力积分。这里还沿用 $|f_{xxx}|\le27K^3/40$ 和反射对称条件。

## 主残差

相应的近似转角速率为

$$
 A=-f_{xxxx}+v(P-5B_x/4).
$$

精确转角速率和它之差不超过 $K(16\Delta+5d/4)$，见[代入公式](../../../Migration/RibbonForce.lean)。若 $S|f_s+A|\le Z$，检查
$$
 Z+SK(16\Delta+5d/4)\le 2^{-m_i}
$$
即可。这里 $m_i$ 是网格给出的整数精度，与均值近似 $m$ 分开。应力的四次项只需先后计算 $v^2$ 与 $B^2$，任一步都允许截断高频，只要把丢弃部分纳入误差。

## 两个标量

若 $S\Delta\le10^{-12}$，则[半径与单点高度](Point.zh.md)的检测中，可以用 $m$ 代替 $\langle W\rangle$，用 $P(0)$ 代替 $DW(0)$。对应的两项残差上限分别取 $5\times10^{-11}$ 和 $6\times10^{-7}$。这时用到的乘法仍然只涉及一元函数。

[Witness](../../../Migration/RibbonFinal.lean) 把全部检验组合成同一个条件命题。要得出新例子的无条件结论，还须核验具体系数和端点条件。
