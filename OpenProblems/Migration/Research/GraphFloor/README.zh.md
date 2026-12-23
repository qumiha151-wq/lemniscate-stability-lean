# 非线性图像的三次漂移与一致高度下界

[`Graph.periodic_family`](../../Migration/Carrier/WaveFlow/GraphFloor.lean) 同时给出[原手稿](../Simple/Simple.tex)第 6 节式 (6.2) 的解、式 (6.3) 的两个误差界和式 (6.4) 的逐点下界。

存在 $\delta,C>0$，使任意 $0\le\lambda\le\delta$、$0\le b\le1$ 都可以取 $a=\lambda b$，用同一条解析分支构造初值为 $a(\cos x-\cos 2x)$ 的解 $v$。记 $M(t)$ 为它的空间平均，$M_\infty$ 为极限平均。则
$$
\begin{aligned}
 |M'(t)+\tfrac32 a^3 e^{-18t}|&\le (C/2)|a|^5e^{-t/2} &&(t>0),\\
 |M_\infty+a^3/12|&\le C|a|^5,\\
 v(t,x)&\ge -a^3/12-C\lambda^5-C\lambda e^{-t/2} &&(t\ge0).
\end{aligned}
$$
`Estimates.pointwise` 还给出了带绝对值的双侧估计。时间、位置和振幅缩放因子 $b$ 都不影响这里的常数。

## 为什么是负十二分之一

[`Law.translation`](../../Migration/Carrier/WaveFlow/CubicTranslation.lean) 从方程直接证明，解算子初值常数的相反数就是强迫的时空积分，空间一维使用周期平均。对振幅平方为零时的强迫，`Graph.cubic_average` 通过周期通量消去全导数，留下线性解二阶空间导数的立方平均乘以 $-1/2$。这个平均由[三次漂移计算](../../Migration/Drift/Spectrum.lean)精确给出。`Graph.cubic_rate` 和 `Graph.cubic_shift` 分别得到 $-\frac32 e^{-18t}$ 和 $-1/12$。

## 余项

[解析解分支](../PeriodicGraph/README.zh.md)满足 $\|H(a^2)-H(0)\|\le (C/2)a^2$。对它施加有界线性解算子，再乘上原来的 $a^3$，得到五次余项。这里的结论针对周期图像。闭曲线两端与图像区域的比较还需要单独证明。

## 接续证明

[相位周期问题的非线性解](../PeriodicPhase/README.zh.md)构造耦合相位方程的解，保留终端平均并证明零质量条件。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.GraphFloorAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 32 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/GraphFloorAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 488 个声明，其中 393 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
