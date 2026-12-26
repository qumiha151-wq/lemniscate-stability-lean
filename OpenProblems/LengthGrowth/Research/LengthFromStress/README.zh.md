# 原应力反演与振荡器的长度修正

[原稿](../LongChords/LengthRecovery.md) · [归一化应力恢复](../StrongStress/README.zh.md) · [长度定理](../../LengthGrowth/LongChords/LengthFromStress.lean)

## 平面反演

[`Planar.inv_metric` 和 `Pair.full_stress`](../../LengthGrowth/LongChords/ReverseStress.lean) 用恒等式
$$
 \left|\frac{v}{|v|^2}-\frac{w}{|w|^2}\right|^2
 =\frac{|v-w|^2}{|v|^2|w|^2}.
$$
若 $V_j=m_j W_j/|W_j|^2$ 与极限都远离零，且 $m_j$ 有界并一致收敛，则前一节的两个坐标估计推出原应力 $W_j$ 在空间 $L^2$ 中收敛，且关于内部紧时间区间一致。`Pair.coarse_length` 同时给出 $\int |V_j|$ 的收敛。

## 原曲线长度的系数

令 $T=L_j/K_j$，$\epsilon=K_j^{-2}$，$r=\sqrt S$，$U$ 为振荡器，$b$ 为 $U^2/2$ 的周期均值。这里的 $r$ 专用于有限频率的计算。取
$$
 R(p)=\int_0^p (U^2/2-b).
$$
[`Oscillation.Orbit.winding` 和 `Wave.length_estimate`](../../LengthGrowth/LongChords/OscillatorLength.lean) 给出周期端点相消和
$$
 \left|bT-\int_0^1 |V_j|\,dy\right|
 \le C^5\sqrt{C\epsilon^2 d}+C^3\epsilon^2,\qquad d=\int_0^T f^2\,d\sigma .
$$
证明在弧长坐标中对 $\epsilon R(\phi)/r$ 求导。`Wave` 列明相位导数、应力模长的导数、绕数、弯曲能坐标换元和统一界。它没有把长度误差本身放入假设。

`Planar.RecoveryLimit.Pair.original_length` 将该估计与端点耗散及强收敛合并，得到 $L_j/K_j\to b^{-1}\int|X_y|\,dy$，在物理时间内部紧区间上一致成立。该陈述使用 `Pair` 与 `Wave` 的数据。从原自由弹性流建立这些输入和有效相位坐标，均须单独核对。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.LengthFromStressAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 188 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/LengthFromStressAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 858 个声明，其中 592 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
