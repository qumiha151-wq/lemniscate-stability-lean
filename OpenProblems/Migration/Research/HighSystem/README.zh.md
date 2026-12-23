# 高频解在真实时间上满足的三行方程

[`Lines.high_equation`、`Equation.flux` 和 `physical_ends`](../../Migration/Carrier/TimeSynthesis/HighSystem.lean) 将[整组空间积分](../CommonIntegral/README.zh.md)和[时间微分](../ShiftedTime/README.zh.md)合为第 3 节的高频近似右逆。

## 方程与符号

取 $T=\partial_t+1/2$，$s=\sin q$，$c=\cos q$，$a=b(t,0)$，$b-a=sr$，$M=s^2+d^2c^2$。记 $G,J,P$ 为按当时厚度组装的输入，$E_y$ 为高度误差，$P_c$ 为[按实际半径归一化的质量修正](../MovingRadius/README.zh.md)。合成后的状态逐点满足

$$
\begin{aligned}
 (T+1)y+y''-2dr &= G+E_y,\\
 [s^2(b-a)]' &= \frac{s^2}{M}(I+J),\\
 I' &= T(Mb+2dc z+P-R P_c).
\end{aligned}
$$

中间一行没有误差。Lean 先验证 $M(b'+2cr)=I+J$，再由乘法法则得到通量公式，始终无需除以 $s$。两端的 $z,I,b'$ 都为零，$z=y'$，$r$ 在零点连续。

## 条件与界

在 `Thin` 和 `Parameters.Control` 成立时，三行等式需要 $k\ge2$、$J_{\rm time}\ge k+48$，这里 $J_{\rm time}$ 表示时间正则阶数。取 $J_{\rm time}\ge k+55$，对充分大的 $n$，[误差估计](../HighFrequencyGain/README.zh.md)给出 $E_y$ 的 $\mu E_k$ 范数至多为输入振幅的 $n^{-0.25}$ 倍，$P_c$ 的 $E_k$ 范数至多为 $n^{-0.01}$ 倍。

## 接续证明

[连续频谱的完备空间](../FrequencySpace/README.zh.md)证明归一化频谱空间完备，保留反射对称性，并把联合连续性换成空间一致范数连续性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeSynthesis.HighSystemAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 168 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeSynthesis/HighSystemAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeSynthesis` 中 640 个声明，其中 457 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
