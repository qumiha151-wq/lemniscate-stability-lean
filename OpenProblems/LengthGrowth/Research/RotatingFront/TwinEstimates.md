# 整条正时间轴上的弱响应

[主定理 bell_solution](../../LengthGrowth/ActualFlow/BellOutcome.lean) 已经不再假设[解析稿](CandidateLengthExample.md)的式 (1)。对所有充分大的初始四分之一长度 $R$，存在响应族，且在该族外力球 $\|g\|\le 1/R$ 内，满足自洽方程的外力唯一。这里的唯一性仅针对该球内的外力。

[自洽方程](../../LengthGrowth/ActualFlow/ReadBudget.lean) 包含移动区间上的弱方程、四分之一长度律和初始位置条件。主定理同时给出时间导数的局部平方可积性、空间各阶代表到四阶的加权平方可积性，以及任意固定 $\delta$ 的标量极限
$$
 \lim_{t\to\infty}\frac{4(\delta+2t)^{1/4}\ell(\log(\delta+2t)/2)}
 {t^{1/4}\log t}=2\cdot 2^{1/4}\omega .
$$
在证明正时间光滑性并恢复闭曲线之前，不能把这个标量极限直接称为光滑自由弹性流的长度定理。

## 同时估计两次响应

固定一个时间切片，写 $L=R+\omega\tau$、$H=R\|g-j\|$。在同一区间上对两组读数 $f,\tilde f$ 同时要求
$$
 \|f\|,\ \|\tilde f\|\le A,\qquad \|f-\tilde f\|\le AH .
$$
[这三个不等式](../../LengthGrowth/ActualFlow/BellTwin.lean) 既可用于一致范数，也可用于 $L^2$。无须除以 $H$，故可直接取 $g=j=0$。用乘积差公式与柯西不等式得到以下通用运算。表内 $A,B$ 为两个因子的界。

| 运算 | 输入 | 输出 | 界 |
| --- | --- | --- | --- |
| 逐点乘积 | 两个一致范数 | 一致范数 | $2AB$ |
| 逐点乘积 | 一致范数与 $L^2$ | $L^2$ | $2AB$ |
| 从零到 $x$ 的乘积积分 | 两个 $L^2$ | 一致范数 | $2AB$ |
| 区间上的范数转换 | 一致范数 | $L^2$ | $A\sqrt L$ |

令 $Y=B_0R^{-1}e^{-\eta\tau}\le1$。[实际列估计](../../LengthGrowth/ActualFlow/BellColumns.lean) 给出 $U,U_s$ 的两种范数和 $U_{ss}$ 的 $L^2$ 范数均有上述 $Y$ 界，伸缩及剖面的零至二阶导数均有常数界。三个非线性项的处理如下。

1. [局部多项式](../../LengthGrowth/ActualFlow/BellPoly.lean) 的每项都含两个小因子。把一个放在 $L^2$，其余放在一致范数，得 $CY^2$。
2. [一阶速度变分](../../LengthGrowth/ActualFlow/BellVary.lean) 的积分用一次范数转换，得 $C(1+\sqrt L)Y$。再乘 $U_s$ 得 $C(1+\sqrt L)Y^2$。
3. [二阶速度余项](../../LengthGrowth/ActualFlow/BellQuadratic.lean) 的被积函数写成 $U_s^2-(3K^2+2KU+U^2/2)U^2$。积分内配对两个 $L^2$ 小因子，一致范数界为 $CY^2$。最后与 $K_s+U_s$ 相乘并转换一次范数。

[合并](../../LengthGrowth/ActualFlow/BellFull.lean) 只花费一份 $1+\sqrt L$。线性截断项中，积分长度 $x$ 被指数衰减的 $K_s(mx)$ 抵消。[截断余项](../../LengthGrowth/ActualFlow/BellBudget.lean) 使用 $e^{-L/64}\le 128^2 R^{-2}e^{-2\eta\tau}$。整个估计未增加数值证书。

## 与真实弱导数对接

[导数识别](../../LengthGrowth/ActualFlow/BellJet.lean) 只在空间开区间内使用二阶导数。积分仅需要零阶和一阶读数。[逐点恒等式](../../LengthGrowth/ActualFlow/BellIdentity.lean) 由此确定实际余项的范数，端点取值无影响。[rest_uniform](../../LengthGrowth/ActualFlow/BellRest.lean) 给出与时间和初始长度无关的 $G$，使余项的 $L^2$ 界为 $G R^{-2}(1+\sqrt L)e^{-2\eta\tau}$，差的界乘 $H$。代入[闭球判据](../../LengthGrowth/ActualFlow/ReadTestCore.lean) 就得到上述弱响应。

[本阶段核验记录](TwinEstimatesVerification.json)
