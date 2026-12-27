# 平移投影在真实曲线序列上的形式

[原稿式 (9)](../LongChords/MacroscopicPhase.md) · [应力权重](../StressWeights/README.zh.md) · [最终定理](../../LengthGrowth/LongChords/MaterialProjection.lean)

给定 [`Profile`](../../LengthGrowth/LongChords/CommonProfile.lean) 中选取的序列，`ForceTest.translation_projection` 证明，对每个连续的周期空间测试 $\phi$、每个可测时钟时间集 $E$ 以及任一单位坐标投影 $J$，

$$
\int_E \alpha_j \int \phi(y)\, f_j\,
J\big(3e_j N_j+2p_j T_j-3b S_j N_j\big)\,d\sigma\,d\tau \longrightarrow 0.
$$

这里 $e_j=u_j^2/2$，$S_j=|e_jT_j+p_jN_j|$，$b$ 为四次振子的平均值。这个弱形式可以直接用于极限方程。

* [`StressPatching`](../../LengthGrowth/LongChords/StressPatching.lean) 用紧性把固定应力上的严格误差界延伸到一个邻域。取半径减半的有限覆盖，用取值在 $[0,1]$ 的截断函数逐次拼接。每次在内球上使用新测试，在外球外保留旧测试，中间取凸组合。
* [`OrientedFrame`](../../LengthGrowth/LongChords/OrientedFrame.lean) 固定 $W=S\xi$ 后，令 $x=e/S$、$w=p/S$。在基底 $(\xi,i\xi)$ 上，$T=(x,-w)$，$N=(w,x)$。平移误差的两个坐标是 $S(5xw-3bw)$ 和 $S(5x^2-2-3bx)$。
* [`fixed_stress`](../../LengthGrowth/LongChords/MaterialProjection.lean) 调用[角度算子的多项式近似](../TranslationProjection/README.zh.md)，利用三次相消项中的 $2S^2$ 因子，在每个固定应力上得到任意精度。最后用有限拼接和一致封闭性。

这给出式 (9) 的积分相消结论。耗散下界和坐标演化还需要各自的极限论证。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.MaterialProjectionAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 263 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/MaterialProjectionAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 2948 个声明，其中 2075 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
