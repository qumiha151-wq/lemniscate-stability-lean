# 随应力变化的测试方向

[三次矩相消](../CubicCancellation/README.zh.md) · [强应力恢复](../WeightedStress/README.zh.md) · [自适应测试证明](../../LengthGrowth/LongChords/AdaptiveTests.lean)

原稿第 4 节先固定角度测试，再在给定应力方向上识别平移分量。这里把更换测试方向需要的收敛论证分开。

## 时间测试

[`Testing.WeakZero`](../../LengthGrowth/LongChords/WeakTesting.lean) 表示在每个可测时间集合上积分都趋于零。一致有界且原函数趋于零的序列具有这个性质。用指示函数和有限和就能逐时刻选取有限个已验证的测试。

`diagonal`、`adapt` 再利用可测场的简单函数逼近。若积分不趋于零，可以沿坏子列选取第 $k$ 个简单函数，使其被测试的积分趋于零。逐点的测试差估计和控制收敛排除了这种情形。

## 钟速权重与空间周期

`stress_test` 将这一步用于一对连续应力分量。测试误差的平方由钟速的常数倍控制。钟速较大时，已恢复的应力决定测试方向。钟速较小时，误差界本身保证误差小。

[`approx_test` 和 `loop_exact`](../../LengthGrowth/LongChords/PeriodicTests.lean) 处理空间测试。两次区间平均给出连续周期函数的二阶可微周期逼近。对定义在闭区间上的场先减去端点差的线性插值，再周期延拓。这个操作保持原有的周期场，且对一致距离的放大因子至多为三。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PeriodicTestsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 256 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PeriodicTestsAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 2818 个声明，其中 1968 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
