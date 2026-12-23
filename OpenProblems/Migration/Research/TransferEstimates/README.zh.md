# 时间频率权重与两个高频误差

[`Family.bound`、`high_negative`、`high_height` 和 `high_mass`](../../Migration/Carrier/TimeSynthesis/TransferEstimates.lean) 在[双重积分](../ExactSuperposition/README.zh.md)的输出密度上控制频率权重。设 $\mu(\xi)=(1+|\xi|)^{1/2}$。全频段的 $\mu^\ell E_k$ 权重在 $\ell=0,1,2$ 时可以沿用。若输入频率 $|\eta|\ge n^{0.74}$，还可以保留任意固定的 $\mu^{-\ell}E_k$ 权重。

## 大频移也有控制

设 $\zeta=\xi-\eta$，$D=n^{0.48}$，$F=n^{0.74}$，$P=1+|\zeta|/D$。对高频输入始终有
$$
 F\le 8P^3(1+|\xi|).
$$
若 $|\xi|\ge F/2$，右端足够大。否则 $|\zeta|\ge F/2$，结合 $D^3\le F^2$ 得到同一结论。这使输出恰好落到零频的情形也能用[同一个频移矩界](../WeightedShift/README.zh.md)处理。

## 两个积分估计

对频移核乘以 $i\zeta$，即对随时间变化的符号求导。若核具有文中相应的输入权重与时间衰减，则

- 高度从 $E_k/\mu$ 到 $\mu E_k$ 获得 $D/F$ 因子。
- 质量从 $E_k$ 到 $E_k$，经过输出频率上的 $(1/2+i\xi)^{-1}$ 同样获得 $D/F$ 因子。

以上还乘以明示的常数和一次 $\log n$。分别取 $J\ge k+55$ 和 $J\ge k+54$ 即可。这一步处理给定频移核的积分估计，质量从上半径换回真实半径的代价见[固定上半径](../FullMassBounds/README.zh.md)。

## 接续证明

[时变频谱的逐点合成](../JointSynthesis/README.zh.md)证明合成频谱联合连续、可积，逆变换对每个时刻和角度都给出原积分，并保留频率权重。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeSynthesis.TransferEstimatesAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 160 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeSynthesis/TransferEstimatesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeSynthesis` 中 344 个声明，其中 223 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
