# 半直线上的非线性周期图像

[`Graph.small_data`](../../Migration/Carrier/WaveFlow/PeriodicGraph.lean) 对充分小的实数 $a$ 给出定义在整个 $t\ge0$ 上的 $2\pi$ 周期图像 $v$。它满足
$$
v(0,x)=a(\cos x-\cos(2x)).
$$
全部空间导数关于时空联合连续。`Motion.conservative` 在 $t>0$ 给出[手稿](../Simple/Simple.tex)的式 (6.2)。`Motion.normal` 确认几何符号
$$
 \frac{v_t}{\sqrt{1+v_x^2}}=-\left(\partial_{\rm arc}^2 k+\frac{k^3}{2}\right),
 \qquad k=\frac{v_{xx}}{(1+v_x^2)^{3/2}}.
$$

## 如何处理非线性

写 $z=a^2$。令 $U$ 是二项初值的线性演化，$R$ 是[四阶解算子](../LinearWaves/README.zh.md)。先在衰减路径空间中求 $H(z)$，然后置
$$
 v(t,x)=aU(t,x)+a^3\big[(RH(z))(t,x)-(RH(z))(0,0)\big].
$$
$RH(z)$ 在零时刻的值与 $x$ 无关，所以初值完全保留。

[`Graph.source`](../../Migration/Carrier/WaveFlow/GraphPolynomial.lean) 将原方程乘以 $(1+v_x^2)^4$，得到关于 $z,H$ 的多项式方程 $H=G(z,H)$。在 $z=0$ 时右边与 $H$ 无关，故残差关于 $H$ 的导数是恒等算子。[`coefficient_branch`](../../Migration/Carrier/WaveFlow/AnalyticProfiles.lean) 给出关于 $z$ 的实解析解。`speed_identity` 将多项式等式还原为原方程，在 $a=0$ 处也成立。

`height_limit` 证明最终高度为 $-a^3(RH(z))(0,0)$。三次系数的数值和一致误差估计需要对该常数作进一步计算。

## 接续证明

[非线性图像的三次漂移与一致高度下界](../GraphFloor/README.zh.md)证明最终平移的三次系数和适用于所有小振幅的五次误差界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.WaveFlow.PeriodicGraphAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 23 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/WaveFlow/PeriodicGraphAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.WaveFlow` 中 428 个声明，其中 344 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
