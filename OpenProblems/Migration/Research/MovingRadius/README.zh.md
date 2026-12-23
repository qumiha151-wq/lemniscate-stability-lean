# 把质量修正换回实际半径

[`Multiplier.action`、`Lines.mass_price` 和 `Lines.exact_mass`](../../Migration/Carrier/TimeSynthesis/MovingRadius.lean) 完成[时间微分公式](../ShiftedTime/README.zh.md)中半径的转换。

## 通用乘法公式

若 $m(q,\delta)$ 满足对数厚度导数估计，把 $P(\eta,q)m(q,\delta)$ 作为符号直接合成。这一步的输出频谱连续、可积，逆变换等于

$$
 m(q,d(t))\,\mathcal F^{-1}P(t,q).
$$

定理保留 $\mu^\ell E_k$ 权重，其中 $\ell=0,1,2$。对 $R=|\sin q|+d$，$R_\pm$ 分别取厚度上、下界，证明了四个乘子的估计。

| 乘子 | 振幅上界 |
| --- | --- |
| $R_+/R$ | $n^{0.24}$ |
| $R_-/R$ | $1$ |
| $d/R$ | $1$ |
| $d$ | $n^{-0.77}$ |

## 质量方程

记 $u$ 为时变合成，$H$ 为包括输入项的完整质量符号，$T=\partial_t+1/2$。设

$$
 P_c(t,q)=\frac{R_+(q)}{R(t,q)}
  \mathcal F^{-1}\left(\frac{C_1(H/R_+)}{1/2+i\xi}\right)(t,q).
$$

则 $T[u(H)-R P_c]=u(\omega H)$ 对每个时刻和角度成立。证明先把 $R P_c$ 化为固定半径乘以原始修正，再用已验证的微分公式。`massPrice` 给出 $P_c$ 的 $E_k$ 界，其中已经计入 $n^{0.24}$ 的代价。

## 接续证明

[两个高频误差的最终幂次](../HighFrequencyGain/README.zh.md)证明高度误差至多为输入的四分之一次负幂量级，质量修正满足文稿要求的百分之一次负幂界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeSynthesis.MovingRadiusAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 165 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeSynthesis/MovingRadiusAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeSynthesis` 中 535 个声明，其中 368 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
