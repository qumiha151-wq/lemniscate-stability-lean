# 快脉冲、正时间权与共同截断

[`pulse_bounds`、`pulse_signs`、`weight_coeff` 和 `cutoff_exists`](../../Migration/Carrier/ProfileConstruction/PulseExtension.lean) 验证 `ProfileBounds` 中的快剖面和时空乘子。

快剖面先按指定权重延拓，再对全部时间恢复 Fourier 密度。对 `α=0` 和 `α=1/2`，过去半轴分别恢复原函数和乘以 `exp(−t/2)` 的函数。七个分量都保留反射符号。正时间权另用一个反射热模态，在过去半轴上等于 `exp(t/2)`。

取脉冲支集上 `sin⁴q` 的正下界 `a`。使用一个共同的连续截断 `H(q)=sin³q/max(a,sin⁴q)`。在脉冲区 `sin q·H(q)=1`，在转点附近它四阶消失，同时满足奇、偶热解局部消去需要的两种界。

局部项在选定的光滑频带上启用。其余频带只用于统一估计，未要求它们满足物理匹配。

## 接续证明

[偶频热解的整体与局部界](../EvenProfiles/README.zh.md)把偶频热解接入全时间范数，证明带权端点控制和脉冲区增强。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.ProfileConstruction.PulseExtensionAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 212 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/ProfileConstruction/PulseExtensionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.ProfileConstruction` 中 94 个声明，其中 62 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
