# 整条曲线最低高度的三阶系数

[极限定理](../../Migration/Carrier/MinimumHeight/ExactMinimum.lean) · [双边估计](../../Migration/Carrier/MinimumHeight/NearMinimum.lean) · [原稿第 7 节](../Simple/Simple.tex)

在普通演化的放大坐标中，设 $n$ 为偶数频率，$\lambda=n^{-\kappa}$，$\delta=\lambda^{1/12}$，$0<\kappa\le 10^{-4}$，$T=10\kappa\log n$。令 $m_n$ 为时刻 $T$ 整个闭曲线图像的最低高度，$C_n$ 为切换时刻的常数位移。则

$$
 nC_n-5\delta^{37}\ \le\ m_n\ \le\ nC_n+\delta^{37},
 \qquad
 \lim_{n\to\infty}\frac{m_n}{\lambda^3}=\frac{m_0}{12}>0.
$$

$m_0$ 是固定脉冲的三阶平均值。公式给出第 7 节式 (7.8) 的下界，并补上同阶上界。这里的 $n$ 计数宏观相位曲线的波动，与[能量公式](../EnergySequence/README.zh.md)中后来添加的微观振荡次数 $N$ 不同。

## 下界只需移动水平线

[`level`](../../Migration/Carrier/MinimumHeight/MeanHeight.lean) 把零高度放在任意低于 $nC_n-5\delta^{37}$ 的直线上。平移保持弯曲能密度和速度方程，原有的[分离证明](../EmbeddedMigration/README.zh.md)仍适用。让直线上升即得下界。

## 上界需要找到一个仍接近平均位移的点

1. [`persists`](../../Migration/Carrier/MinimumHeight/LocalRetention.lean) 对一般的光滑闭合自由流证明局部结论。以初始曲线上的一点为圆心，如果加权弯曲能至多为 $\delta^{18}$、局部加权长度至多为 $\delta^{-5}$，且满足定理中的时间和小参数条件，终态必有一点到圆心的距离至多为 $2\delta^{-4}$。证明在加权长度的变化率估计中选负号，得到加权长度损失至多为 $1/2$。没有跟踪固定材料点。
2. [`witness`](../../Migration/Carrier/MinimumHeight/NearMinimum.lean) 选择 $q=\arcsin\delta$。这里已经离开抬高的折返点，脉冲仍为零。上一步给出附近一个终态点。将圆心改为该点并重新核对两端的能量界后，可对上下两条弧使用同一个高度为 $nC_n$ 的常数图解。终态点的高度与 $nC_n$ 相差至多 $\delta^{37}$。
3. [`uniform`](../../Migration/Carrier/MinimumHeight/ExactMinimum.lean) 同时证明每个充分大的偶数频率都存在合格解，误差对所有合格的切换和普通演化一致。[`along` 和 `actual`](../../Migration/Carrier/MinimumHeight/ExactMinimum.lean) 分别给出任意可行序列和一组实际解的极限。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MinimumHeight.ExactMinimumAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1603 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MinimumHeight/ExactMinimumAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MinimumHeight` 中 42 个声明，其中 38 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
