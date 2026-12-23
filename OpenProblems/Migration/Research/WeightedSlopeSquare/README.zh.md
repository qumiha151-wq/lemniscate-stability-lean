# 式（4.11）的无对数界

[`Square.at_scale`](../../Migration/Carrier/TimeAlgebra/WeightedSlopeSquare.lean) 给出精确尺度下的估计。取 $N\ge16$、$0\le\kappa\le10^{-4}$，$m=\lceil N^{0.23}\rceil$，$D_*=N^{-0.78}$，$e=N^{-1-3.5\kappa}$。对任意符合条件的递减频带、$K\ge2$、$J\ge K+1$，令
$$
 W_s(t,q)=e^{-t/2}\bigl(Z(t,q)^2-d_\infty^2\cos^2 q\bigr).
$$
则 $W_s$ 和 $\partial_t W_s$ 在整条实轴上有连续的绝对可积傅里叶密度，满足
$$
 |W_s|_0+|\partial_t W_s|_0\le C_{J,K} N^{-1.10}.
$$
常数中没有大参数的对数。`Square.W_past` 和 `Square.Wt_past` 验证在 $t\le0$ 上得到的就是原热解所定义的函数及其导数，包含切换时刻。

## 为什么能消去对数

将斜率写成 $Z=H+z$，其中 $H=d_\infty\cos q$，$z$ 是去掉首谐波的部分。利用
$$
 W_s=e^{-t/2}z(z+2H),\qquad
 \partial_t W_s=2e^{-t/2}z_t(z+H)-W_s/2 .
$$
指数权只给第一个因子。两个乘积共同使用[按模态缩放的积分估计](../HeatIntegral/README.zh.md)。`Square.joint` 给出 $C_{J,K}m^2D_*^2$ 的控制，最后由 $2(0.23)-2(0.78)=-1.10$ 得出结论。

## 接续证明

[热模态的任意阶空间频率差分](../HeatSymbolDifferences/README.zh.md)对精确有理式计算相邻差分，所有阶数共用一个乘积和倒数归纳。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeAlgebra.WeightedSlopeSquareAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 23 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeAlgebra/WeightedSlopeSquareAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeAlgebra` 中 104 个声明，其中 85 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
