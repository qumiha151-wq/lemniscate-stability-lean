# 旋转参数的指定区间与双侧聚点

[验收项 S1](../../../Completion.zh.md) · [研究稿](../../Pitch/PitchAccumulation.txt) · [给出具体网格的 Lean 证明](../../PitchLinuxFollowup/Branch/ConcreteDensity.lean) · [编译和公理记录](../../PitchLinuxFollowup/Branch/Density.json)

设 $b_0$ 为[原证书](../../RotatingCertificate/classification_odd_branch_interval/shooting_certificate.json)中的十进制中心值。`Branch.specified_interval` 证明在

$$
  (b_0-5\cdot10^{-34},\; b_0+5\cdot10^{-34})
$$

内存在可数稠密的正旋转参数集，全部由实际非圆闭合剖面实现。原认证根的旋转参数是同一分支上不同闭合参数的双侧聚点。区间中点是有理输入值，认证根由射击方程确定。两者在证明中分开处理。

### 证明入口

1. [`BranchImage`](../../SolitonClassification/Branch/BranchImage.lean) 直接使用半径 $10^{-24}$ 的已认证大立方体。改变转角目标 $t$，取 $|t|\le10^{-26}$。预条件矩阵末列的相应分量小于 $-10.5$。`endpoints` 控制两个端点相对证书中心的误差，可覆盖原稿指定区间。
2. [`PitchDensity`](../../SolitonClassification/Branch/PitchDensity.lean) 将有理转角映成可数稠密集。`Chart.actual` 验证闭合和曲率非常数。`Chart.root` 用球内唯一性识别旧认证根。`Chart.two_sided` 处理任意正邻域。
3. [`certified_chart`](../../PitchLinuxFollowup/Branch/ConcreteDensity.lean) 把[原始两组各 4,000 步的网格](https://github.com/qumiha151-wq/lemniscate-stability-lean/actions/runs/44650976356)代入，消去射击估计的全部前提。它和 `specified_interval` 已独立编译。最后一个模块直接或间接导入 12,139 个工程证明文件。未重新逐步生成网格。
4. 早期[稠密性检查](https://github.com/qumiha151-wq/lemniscate-stability-lean/actions/runs/44657378217)给出某个正区间。本次按[存档记录](../../PitchLinuxFollowup/Branch/Prior.json)复核了两次构建的 12,390 个公开证明文件。核验记录分别保存原工程编译和导入具体网格的编译。

固定能量上限的论断只涉及这条分支。

## 复核

在 [SolitonClassification](../../lakefile.lean) 运行 `lake build SolitonClassification.Branch.PitchDensityAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 90 个模块，未变动的依赖按哈希复用。[公理检查](../../SolitonClassification/Branch/PitchDensityAudit.lean)覆盖本次导入的 `SolitonClassification.Rotating.Branch` 中 73 个声明，其中 47 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
