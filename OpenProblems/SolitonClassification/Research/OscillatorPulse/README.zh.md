# 立方根相位下的符号比较

[分类索引](../NearMinimum/README.zh.md) · [需要排除的差分](../MarkedAlternative/README.zh.md) · [研究稿第 3 节](../HighStress/NearMinimumClassification.md)

目标是利用闭合条件排除非零差分。对两个归一化差分 $M,N$，先证明一个独立于曲线的比较定理。

## 从局部误差到终点符号

在正区间 $[a,b]$ 上，设
$$
 |tM'+3M-uN|\le C/t,\qquad |N'-vM-PD|\le C/t^2,
 \qquad 0\le u\le 6,\quad 0\le v,P\le Ck,\quad kb\le H.
$$
[PhaseComparison](../../SolitonClassification/NearMinimum/PhaseComparison.lean) 采用同一个正函数
$$
 F(t)=(\varepsilon+C/a-C/t)\exp(3Ckt)
$$
同时控制 $M+2F$ 与 $N+F$。乘上 $t^3$ 后，第一式的阻尼项恰好消去。该估计只依赖 $H$，允许区间长度趋于无穷。

[TerminalSigns](../../SolitonClassification/NearMinimum/TerminalSigns.lean) 假设对每个充分大的固定起点，两个初值随序列趋于零，且 $P$ 在区间上有正的累积下界。若 $D$ 的极限为正，终点 $N$ 保持严格正下界。负号情形对称，零极限则给出两分量在远端的一致衰减。`PhaseOrder.cancel` 说明，两个同号响应若同时满足一项相等、一项相反，两个驱动参数都必须为零。

## 振子的正性

[OscillatorPulse](../../SolitonClassification/NearMinimum/OscillatorPulse.lean) 使用仓库中的相位约定 $t^3=\sqrt2\,\phi$。记带符号振子为 $U,V$，$u_0=U^2/2$。精确恒等式
$$
             (t^3-UV)'=9t^2u_0^2
$$
与 $0\le u_0\le1$ 给出 $3k^3t^2u_0$ 在该窗口上的正积分下界。由此可以检验比较定理所需的累积条件。

本页证明比较原理与振子恒等式。实际曲线的差分满足这些误差界、并能接上两个闭合条件，还需另作验证。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.NearMinimum.OscillatorPulseAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1630 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/NearMinimum/OscillatorPulseAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.NearMinimum` 中 1691 个声明，其中 1182 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
