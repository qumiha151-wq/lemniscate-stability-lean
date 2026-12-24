# 热斜率平方的固定解

[`shifted_square`、`scaled_preparation` 和 `actual_preparation`](../../Migration/Carrier/SlowSource/SquarePreparation.lean) 把第 4 节的真实厚度、全线实值右逆和固定质量解放在同一组参数下。`square_past` 核对 `t ≤ 0` 时使用的输入恰是式 (4.11) 的慢斜率平方差。

对 `k ≥ 2` 和 `J ≥ k + 55`，在充分大的 `N` 上同时得到：

- 五分量输入到十一分量输出的实值求解器，上界 `C(1 + log N)^j`。
- 纯质量 `W_s` 的固定实解，上界 `C(1 + log N)^j N^(−1.10)`。

证明使用傅里叶反演唯一性来辨认时间导数。延拓后奇频余弦的反射变号在平方中消去。上述两项都是后续非线性不动点构造的输入。

## 接续证明

[正则修正的闭球定理](../CorrectionBall/README.zh.md)核对球半径和全部幂次，证明条件压缩及实值方程重建。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SlowSource.SquarePreparationAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 192 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SlowSource/SquarePreparationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SlowSource` 中 122 个声明，其中 90 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
