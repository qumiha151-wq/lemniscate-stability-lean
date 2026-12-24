# 拐点计数与相位水平

[`Trip.return_count` 和 `Trip.count`](../../SolitonClassification/Spiral/InflectionCount.lean) · [旋转解的分步证明](../RotatingFamily/README.zh.md)

**回返段**　任意编号为 `n` 的射击解，其回返开区间恰有 `n` 个曲率零点，每一个都是单纯零点。

## 不要求相位处处递增

[单向穿越](../../SolitonClassification/Spiral/ReturnLevels.lean)　设连续函数在取到某个值时导数总是严格为正。一旦到达该水平，以后它就始终在其上方。否则先在右侧取一点，函数值严格高于给定水平，再取其后首次降回该水平的点。后一点左侧的函数值应低于该水平，与首次降回矛盾。

相位从 `0` 与 `P/2` 之间出发，终止于 `(n+1)P/2`。相位取到任意整数倍的 `P/2` 时，曲率为零，应力严格为正，因而相位导数严格为正，曲率导数也非零。所以开区间上的曲率零点与整数 `1,…,n` 一一对应。

## 从弧长到全周期

慢时间到实际弧长的严格递增变换保持基数。若出发段从一个单纯拐点开始且其后曲率为正，即满足 `Outgoing`，则把前半周期的 `n` 个内部拐点与其中心对称像配对，再计入两个中心拐点，得到

$$ N=2(n+1). $$

[`Count.crossings_count`](../../SolitonClassification/Spiral/InflectionCount.lean) 也给出同一个变号次数。周期取半开区间，首尾只计一次。这里 `Outgoing` 是全周期定理的显式假设，回返段的计数本身无此假设。

## 复核

在 [SolitonClassification](../../) 运行 `lake build SolitonClassification.Spiral.InflectionCountAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1529 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Spiral/InflectionCountAudit.lean)覆盖本次导入的 `ClosedSimilarity.Limits.Spiral` 中 1447 个声明，其中 1082 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
