# 终时的加权变差估计

[目录](../LongChords/README.zh.md) · [原稿](../LongChords/VariationalChords.md) · [时间变分](../ChargeFlux/README.zh.md)

固定终时 $T>0$，记 $R=\max_{0\le t\le T} t^{1/4}E(t)$，$L_0=L(0)$。对单位坐标投影 $f$、$q\ge 1$ 和 $\lambda=T^{-1/2}$，令
$$
 J(t)=\min_u\left(q^2\int |u_s|\,ds+
 \int (k^2/2+\lambda)(u-f)^2\,ds\right).
$$
[`upperRecord.terminal`](../../LengthGrowth/LongChords/TerminalCharge.lean) 给出
$$
 J(T)\le e^4\left(6q^2 L_0+10^8 q R T^{1/4}\right).
$$
`record_at` 可直接取上述运行最大值。常数只用于获得与流、时间和投影无关的估计。

## 证明

1. [消去空间应力项](../../LengthGrowth/LongChords/ChargeDissipation.lean)。复用 [物理应力总量界](../../LengthGrowth/ActualFlow/PhysicalStressMass.lean) 和 [滑动平均](../../LengthGrowth/LongChords/ArcStress.lean)。对每个正时间和 $d>0$，有在该时刻接触 $J$ 的可导上界，导数不超过
   $4\lambda^2(J+L)+400000 q(E/d+L/d^2+dD)$。
2. [消去耗散](../../LengthGrowth/LongChords/ChargeComparison.lean)。取 $d=\sqrt t$ 并考虑 $U(t)=J(t)+400000 q\sqrt t\,E(t)$。由 $E'=-D$ 抵消 $dD$ 项。同一个能量恒等式还给出 $L(t)\le L_0+4Rt^{1/4}$。
3. 比较 $U$ 与 $B(t)=e^{4t/T}(6q^2 L_0+10^8 q R t^{1/4})$。零时刻严格低于 $B$。若有接触，则 $J\le q^2L$ 和长度界推出 $L(t)\le 5Rt^{1/4}$。此时可导上界的导数严格小于 $B'(t)$。在最后一次接触处向右考察即排除越界。因而计算中无需在零时刻积分 $L(t)/t$。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.TerminalChargeAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 85 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/TerminalChargeAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 318 个声明，其中 253 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
