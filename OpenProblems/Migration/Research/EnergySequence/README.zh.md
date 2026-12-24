# 迁移解初值的长度与弯曲能量

[二阶匹配](../../Migration/Carrier/InitialEnergy/MatchedEnergy.lean) · [实际解序列](../../Migration/Carrier/InitialEnergy/EnergySequence.lean) · [迁移定理](../EmbeddedMigration/README.zh.md)

固定间隔比 `B`。[`sequences`](../../Migration/Carrier/InitialEnergy/EnergySequence.lean) 在同一个宏观背景中选择负时间切片 $Y_\alpha$，再让振荡次数 $N$ 趋于无穷。记 $F_N$ 为光滑自由流，$L_N,E_N$ 为它在时刻零的长度和弯曲能量。对充分大的 $N$，初始曲线嵌入，末态与初态的有向间隔大于 $B L_N$，且

$$
L_N\longrightarrow\frac{L(Y_\alpha)}{b},\qquad
\frac{E_N}{N^2}\longrightarrow
\frac b2\langle k_0^2\rangle\int_0^{2\pi}\frac{ds}{|Y_\alpha'(s)|}>0 .
$$

这里 $b$ 是周期波的平均水平速度，$k_0$ 是它的曲率。两个极限和间隔条件都适用于同一组解。

## 怎样把平均公式用于实际解

1. [`matched`](../../Migration/Carrier/InitialEnergy/MatchedEnergy.lean) 对构造中的初始曲线验证两阶导数匹配。对慢变包络求导带来的误差为 $O(N^{-1})$，固定负时间切片上扰动的前两阶导数一致趋零。由此可以使用周期平均公式。
2. [`select_energy`](../../Migration/Carrier/InitialEnergy/EnergySequence.lean) 利用单位惩罚与零惩罚的法向功之差恰为弯曲能量的两倍，证明等速重参数化保持能量。
3. [`restart`](../../Migration/Carrier/InitialEnergy/EnergySequence.lean) 选择内部光滑时间段，同时把长度和能量的改变量控制在 $1/(N+1)$ 内。因此光滑初值保留精确的首项系数。

## 与长度单位无关的下界

[`quadratic`](../../Migration/Carrier/InitialEnergy/EnergySequence.lean) 给出 $E_N L_N/N^2\to K$，其中 $K\ge (2\pi)^2 b\,\mathrm{stress}>0$。这个下界对不同间隔比和背景切片相同。写 $v=|Y_\alpha'|$，将 $(2\pi v-L(Y_\alpha))^2/v$ 积分并展开，就得到所需的 $\int v\int v^{-1}\ge (2\pi)^2$。

[`large`](../../Migration/Carrier/InitialEnergy/EnergySequence.lean) 因此能同时满足任意给定的间隔比和任意给定的初始能量长度积下限。这里描述的是这组构造的能量代价，结论没有给所有迁移解施加二次增长条件。

## 接续证明

[固定长度下的能量](../PrescribedEnergy/README.zh.md)保留精确的能量长度积，并可指定每个非零转数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.InitialEnergy.EnergySequenceAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1619 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/InitialEnergy/EnergySequenceAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.InitialEnergy` 中 39 个声明，其中 37 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
