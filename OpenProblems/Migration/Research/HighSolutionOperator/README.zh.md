# 高频近似右逆的联合定理

[`upper_operators`](../../Migration/Carrier/SpectralData/HighSolutionOperator.lean) 给出第 3 节高频构造的完整算子陈述。设 $k\ge2$，$J\ge k+55$，固定厚度的时间控制常数。存在常数 $C>0$ 和整数 $j$，使得对充分大的 $n$ 和每条满足控制的厚度曲线，有两个有界复线性算子

$$
 S_+:\mathcal D\to\mathcal X,\qquad E_+:\mathcal D\to\mathcal D,
 \qquad \|S_+\|\le C(1+\log n)^j,\qquad \|E_+\|\le n^{-0.01}.
$$

$\mathcal D$ 是[五项输入空间](../FiveInputs/README.zh.md)，$\mathcal X$ 是[解的十一个分量](../SolutionCoordinates/README.zh.md)组成的空间。对每个 $u\in\mathcal D$，$S_+u$ 表示同一个空间解，且三行方程的右端恰好为 $F_+(u)+F(E_+u)$。这里 $F$ 组装原数据，$F_+$ 组装连续高频截断后的数据。

## 证明链

1. `reconstruct` 把三组拆分频谱逐时刻恢复为 $y''$、$I$ 和 $R^2r$。这与空间求逆得到的状态相同。
2. `high_part` 控制所有分量。高度保留 $E_k/\mu$，转点值 $a$ 用 $\mu E_k$，每个拆分项各自满足相应的权重界。
3. `high_spectral_linear` 和 `build_operator` 把逐输入估计变成一个有界复线性解算子。`fullPrice_log` 吸收各项中的对数损失。
4. [高频误差算子](../HighOperator/README.zh.md)给出第二个算子和已验证的[真实时间方程](../HighSystem/README.zh.md)。

高频部分至此包含方程、端点、解范数与误差范数。整个频段的右逆还需要低频部分和对两个误差算子的共同修正。

## 接续证明

[低频高度的周期求解器](../PeriodicSolver/README.zh.md)通过两个一阶积分因子构造周期解，由唯一性得到反射条件及端点值，给出单峰估计。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.SpectralData.HighSolutionOperatorAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 175 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/SpectralData/HighSolutionOperatorAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.SpectralData` 中 481 个声明，其中 328 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
