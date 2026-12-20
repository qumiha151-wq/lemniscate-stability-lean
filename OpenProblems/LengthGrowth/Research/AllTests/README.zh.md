# 六拐点流的弧长分布

[`six_physical_limits`](../../LengthGrowth/Inflections/SixPhysicalLimits.lean) 给出一条转数为零的光滑全时自由弹性流。每时刻恰有六个简单拐点，长度有对数增益。[能量与最大曲率](../EnergyPeaks/README.zh.md)和下述分布结论同时成立。这补齐了[第三部分第七节](../RotatingFront/AllTurning.md)在零转数构造中的各项结论。

令 $Z(t,u)$ 为实际位置，$L(t)$ 为总长度，$\rho=(1+2t)^{1/4}$。有一个固定圆盘包含一切时刻的 $Z/\rho$。对每个连续函数 $f:\mathbb C\to\mathbb R$，均有

$$
\frac1{L(t)}\int_{\gamma_t} f(Z/\rho)\,ds
\longrightarrow \frac1{2\pi}\int_0^{2\pi} f(e^{i\alpha})\,d\alpha .
$$

这里按实际弧长计入重复绕行。Lean 的圆周参数从 $-i$ 出发，积分覆盖整周。

## 为什么连续函数就够了

1. 由[直径收敛和固定过原点](../../LengthGrowth/Inflections/EnclosingDisk.lean)控制大时间的半径。剩余时间只需在一个周期与一个有界时间段的乘积上取最大值。
2. 在该圆盘上取 $g(x)=\min_y(f(y)/D+|x-y|)$。由一致连续性，[选取足够大的常数](../../LengthGrowth/Inflections/CompactTests.lean) $D>0$ 后，$g$ 是全局 1-Lipschitz 函数，且 $|f(x)-Dg(y)|\le\varepsilon+D|x-y|$。无需假设 $f$ 在全平面有界。
3. [正权平均](../../LengthGrowth/Inflections/PositiveAverage.lean)保留误差界。[尺度比较](../../LengthGrowth/Inflections/NaturalScale.lean)允许从精确尺度 $r=(e^2+2(t+b))^{1/4}$ 换到 $\rho$。结合已知的单位 Lipschitz 检验函数极限，就得到[连续函数极限](../../LengthGrowth/Inflections/WeakCircle.lean)与[实际曲线上的结论](../../LengthGrowth/Inflections/PhysicalMeasure.lean)。
4. [任意延迟起点](../../LengthGrowth/Inflections/ShiftedCopies.lean)保留反射与测度公式。[联合结论](../../LengthGrowth/Inflections/SpatialLaws.lean)还保留了精确尺度 $r$ 下的[径向误差、一阶修正和振荡](../Winding/README.zh.md)。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.Inflections.AllTestsAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 794 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/Inflections/AllTestsAudit.lean)覆盖本次导入的 `LengthGrowth` 中 8438 个声明，其中 6358 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
