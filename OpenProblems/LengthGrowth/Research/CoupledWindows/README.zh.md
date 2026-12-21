# 不等长双端的联合校正

这一组结果处理[一般转数第 2 节](../RotatingFront/AllTurning.md)中同时消去两侧截断误差的步骤。固定同一个旋转剖面和同一个容许权重，左右初始长度只需分别超过同一个常数 $N$。整个证明不使用两侧的长度差，也不要求某个输入具有对称性。

## 从自由中心到两个端点

[`arm_solvers`](../../LengthGrowth/TwoEnds/ArmSolver.lean) 用[整线右逆](../CentralEvolution/README.zh.md)的两个分量接收独立的半轴输入。交换输入时，半和不变，半差变号。[中心迹](../../LengthGrowth/TwoEnds/SharedCenter.lean)在几乎每个时间满足全部四个拼接条件，零阶和一阶的匹配对每个时间成立。

- [有限个连续条件](../../LengthGrowth/TwoEnds/FiniteTraces.lean)给出一个一般紧性引理。若有界线性算子在一个映入有限维空间的连续线性映射的核上紧，则它在原空间上紧。证明把算子写成核上的紧算子和有限秩算子之和。
- [自由中心](../../LengthGrowth/TwoEnds/FreeDomain.lean)取零阶与二阶迹作为这两个条件。由此可直接使用奇分量的已知紧性。
- [截断函数之差](../../LengthGrowth/TwoEnds/MovingGap.lean)乘以固定的平方可积函数时强收敛到零。与紧算子复合后得到算子范数收敛，进而得到[随时间移动的一致估计](../../LengthGrowth/TwoEnds/FreeGap.lean)。其余截断误差由[局部导数估计](../../LengthGrowth/TwoEnds/SideWindows.lean)控制。

## 一次校正

[`bothErrors_bound`](../../LengthGrowth/TwoEnds/SideLoads.lean) 在两侧受迫项的乘积空间上证明 $\|E\|\le1/2$。这里 $E$ 包含两侧共用中心产生的耦合项。[`joint_correction`](../../LengthGrowth/TwoEnds/JointCorrection.lean) 给出 $\|S\|\le 2$ 且 $(I+E)S=I$。[`both_equations`](../../LengthGrowth/TwoEnds/SideEquation.lean) 将等式投影回两个移动区间，恢复原来的左右输入。

这一阶段的方程由中心和端点的算子表示。[拼接方程](../ArmRegularity/README.zh.md)进一步消去区间外数据，并验证空间和时间正则性。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.CoupledWindowsAudit`。本组 14 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 429 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/CoupledWindowsAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 773 个声明，其中 577 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
