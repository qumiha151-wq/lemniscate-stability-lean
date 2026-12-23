# 真实脉冲的两项热修正和切换常数

[`Background.estimates`](../../Migration/Carrier/EvenHeat/PulseBalance.lean) 把[脉冲终值](../SwitchMean/README.zh.md)中的实际增益函数 $k$ 代入[一半增益恒等式](../HalfGain/README.zh.md)。对固定的 $1\le K\le J$ 和 $0\le\alpha\le1/2$，它同时证明式（4.10）中的两组傅里叶界和两项的零均值。第一项 $b_1$ 的高度、斜率、二阶导数和斜率连续商都为 $O(|\lambda|^3/n)$，第二项 $b_2$ 的各阶幂次见[抬升估计](../LiftEstimates/README.zh.md)。

## 从五阶余项到各阶空间导数

`Background.gain_size` 将 $k$ 拆成 $\lambda^3\sin(q)d_1(q)^3/6$ 和五阶余项。前者的每阶导数由紧区间上的连续性控制，后者由 $|\lambda|^5\le\varepsilon^2|\lambda|^3$ 控制。这样只需检查每个固定导数阶的一个与 $n,\lambda$ 无关的常数。

## 切换时保留的项

对足够大的偶数 $n$，`Background.terminal` 给出
$$
 y_p(0,q)+b_1(0,q)+b_2(0,q)
 =C_n+\frac{k(q)}{2n}+\frac{\lambda}{n}\sin(q)d_1(q)\psi(nq)+l(q)+\frac{Y_1(0,q)}{n^2}.
$$
`Background.rem_size` 控制最后一项的任意固定阶导数。`Background.shift_error` 单独追踪两项均值误差，得到
$$
 \left|nC_n-\lambda^3 m_0/12\right|\le C|\lambda|^5+C' n^{-1/200}.
$$
这是偶对称部分的恒等式。式（4.1）完整的高度还含奇热解和非线性修正。

## 接续证明

[切换高度的三阶主项和相对误差](../CubicShift/README.zh.md)合并两项误差，得到相对二阶界、严格正下界和厚度之比的极限。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.EvenHeat.PulseBalanceAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 109 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/EvenHeat/PulseBalanceAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.EvenHeat` 中 418 个声明，其中 331 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
