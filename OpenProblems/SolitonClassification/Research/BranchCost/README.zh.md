# 同一旋转分支上的闭合周期与能量代价

[验收项 S1](../../../Completion.zh.md) · [原稿](../../Pitch/PitchAccumulation.txt) · [指定区间和双侧聚点](../PitchDensity/README.zh.md) · [具体网格上的定理](../../PitchLinuxFollowup/Branch/ConcreteCost.lean) · [核验记录](../../PitchLinuxFollowup/Branch/Cost.json)

设一个射击块的总转角除以 $2\pi$ 后为 $u/v$，取既约分数且 $v>0$。`Branch.certified_cost` 对同一已认证分支上的**每个几何闭合周期** $L$ 给出

$$
  L>\frac v{40},\qquad
  E L>\frac{v^2}{1600\sqrt 2},\qquad
  E=\frac12\int_0^L k^2\,ds .
$$

- [`returns` 和 `blocks`](../../SolitonClassification/Branch/ClosingBlocks.lean) 从两个位置坐标的周期推出曲率周期和总转角的整数条件。曲率初值大于 7，前 $1/40$ 长度内曲率大于 6，故曲率导数严格递减。这给出最短正曲率周期的下界，无须假设射击块本原。
- `Member.necessary` 用两个周期的公倍数比较转角。`Member.closes_iff` 验证分支成员几何闭合当且仅当块转角是 $2\pi$ 的有理倍数。
- [`energy_lower`](../../SolitonClassification/Branch/BranchCost.lean) 用一个周期原函数和配方得到 $L\le\sqrt 2 E$。`Chart.finitely_many` 证明每个有限 $EL$ 上限下只有有限多个分支旋转参数。`Chart.escapes` 证明沿互异的有理转角序列，分母和 $EL$ 都趋于无穷。
- [`certified_cost`](../../PitchLinuxFollowup/Branch/ConcreteCost.lean) 以 [`certified_chart`](../../PitchLinuxFollowup/Branch/ConcreteDensity.lean) 消去分支存在性假设。该次编译的依赖图含 12,142 个公开证明文件，沿用两组各 4,000 步的原证书。

上述结论不排除其他分支在相同旋转参数处闭合。

## 复核

在 [SolitonClassification](../../lakefile.lean) 运行 `lake build SolitonClassification.Branch.BranchCostAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 92 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Branch/BranchCostAudit.lean)覆盖本次导入的 `SolitonClassification.Rotating.Branch` 中 120 个声明，其中 79 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
