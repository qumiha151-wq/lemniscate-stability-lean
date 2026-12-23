# 用输入、输出频率之差处理时间微分

[`Slices.time`、`Slices.corrected` 和 `Lines.high_time`](../../Migration/Carrier/TimeSynthesis/ShiftedTime.lean) 证明[高频高度与完整质量](../HighOutputs/README.zh.md)的微分公式。设 $V(G)$ 为符号 $G$ 的合成频谱，$u(G)$ 为逐时刻的逆变换，$\omega(\xi)=1/2+i\xi$。

## 一个恒等式

若输入频率是 $\eta$、输出频率是 $\xi$，则 $i(\xi-\eta)=\omega(\xi)-\omega(\eta)$。把它代入频移积分，得到

$$
 C_1(G)(\xi)=\omega(\xi)V(G)(\xi)-V(\omega G)(\xi).
$$

右端第二项在输入频率上乘 $\omega(\eta)$。共同极限对应的两项正好抵消。因为 $\mu^2 E_k$ 在 $k\ge2$ 时可积，等式两边都是连续、可积的频谱。Lean 逐点验证此等式，再用支配收敛对逆变换求导。

## 两个用途

写 $T=\partial_t+1/2$。在 $J\ge k+48$ 和实际厚度控制下，

$$
 T u(G)=u(\omega G)+\mathcal F^{-1}C_1(G).
$$

高度方程直接使用这个公式。对 $G=H/R_+$，把误差改写为一个质量修正项，得到

$$
 T\left[u(G)-\mathcal F^{-1}\left(C_1(G)/\omega\right)\right]=u(\omega G).
$$

这固定了修正项的符号，也说明为什么质量要包含原输入。微分公式只用到频谱的一阶矩，前一节给出高频增益时用到更高阶的衰减。

## 接续证明

[实际半径下的质量修正](../MovingRadius/README.zh.md)证明四种时变乘子的作用，并给出实际半径下的质量修正界和逐点微分公式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeSynthesis.ShiftedTimeAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 164 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeSynthesis/ShiftedTimeAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeSynthesis` 中 496 个声明，其中 340 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
