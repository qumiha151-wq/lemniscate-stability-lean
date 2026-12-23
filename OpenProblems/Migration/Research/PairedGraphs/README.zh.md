# 两段非线性周期图像的净增益

[`Combined.separation`](../../Migration/Carrier/WaveFlow/PairedGraphs.lean) 在同一个小振幅区间选取两段真实的非线性解。设 $P$ 为相位高度，$v$ 为普通图像，记
$$
 m(a)=\langle P(0)\rangle,\qquad Z(t,x)=m(a)+v(t,x).
$$
`sewn` 证明 $Z(0,x)=P(0,x)$，`Pair.equation` 验证 $Z$ 的普通演化方程。对足够小的 $a>0$，当 $r$ 充分负、$t$ 充分大时，
$$
 Z(t,x)-P(r,y)>a^3/48\qquad\text{对所有 }x,y.
$$

## 从二阶密度得到三次增益

[`Auxiliary.cubic_ratio`](../../Migration/Carrier/WaveFlow/PhaseGain.lean) 使用相位解的实际二阶密度，验证它满足[通用三次恒等式](../../Migration/Drift/Law.lean)中的反向方程。把这个密度代入恒等式时，普通图像的三次泛函不变。于是相位三次系数为 $-2(-1/12)=1/6$，无需重新展开密度的双重频率和。

`Auxiliary.terminal_analytic` 和 `odd_terminal` 给出终端平均的解析性和奇性。`Auxiliary.Estimates.fifth`、`Combined.Pair.limit_error` 和 `Combined.Pair.half` 分别给出
$$
\begin{aligned}
 |m(a)-a^3/6| &\le C|a|^5,\\
 |Z(\infty)-a^3/12| &\le (C+D)|a|^5,\\
 |m(a)/2+v(t,x)| &\le (C/2+D)|a|^5 + D|a|e^{-t/2}\quad(t\ge0).
\end{aligned}
$$
最后一行用于把终端平均的一半沿闭曲线重新分配。`P_bound` 和 `V_bound` 还控制相位解全部空间导数的衰减。

## 适用范围

这是[手稿](../Simple/Simple.tex)式 (4.5) 与第 6 节对同一组周期波的结论。相位和普通演化是两种不同的方程。把周期波放到闭曲线的两条长边上、控制转弯区并实现为同一条自由流，还需要后续几何论证。

## 接续证明

[变振幅相位波的一阶修正方程](../SlowEquations/README.zh.md)给出带有统一范数上界的解析解算子，验证比例系数、高度和密度通量的一阶方程。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.PairedGraphsAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 36 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/PairedGraphsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 677 个声明，其中 538 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
