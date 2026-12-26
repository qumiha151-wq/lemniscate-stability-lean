# 四分之一转动中的平方模比较

[余项索引](../Remainders/README.zh.md) · [坐标与积分](../../SolitonClassification/Remainders/OscillatorAxes.lean) · [误差](../../SolitonClassification/Remainders/MovingErrors.lean) · [平方模比较](../../SolitonClassification/Remainders/SquareTransport.lean)

把位置除以 $D$ 后记为 $U$，应力变量记为 $V$。取沿未扰动方程保持恒定的两个组合
$$F=U\cos x-V\sin x,\qquad G=U\sin x+V\cos x.$$

`Fitted.coarse_frame` 控制两个向量的一阶变化。`Fitted.pair_control` 把 $F$ 的变化投影到一个固定的 $F$ 值上。由于在小应力端应力误差带有因子 $\sin x$，而旋转的两个投影均为二阶，投影变化只有二阶大小。

`Fitted.transport` 交换两个端点再相加，得到平方模的二阶比较。这里仍需沿途的线性应力下界。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Remainders.SquareTransportAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1603 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Remainders/SquareTransportAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Remainders` 中 600 个声明，其中 461 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
