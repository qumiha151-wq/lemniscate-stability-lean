# 三次曲率测试的周期通量

[原稿第 4 节](../LongChords/MacroscopicPhase.md) · [角度投影](../TranslationProjection/README.zh.md) · [余项界](../../LengthGrowth/LongChords/CubicBudget.lean)

设 $x$ 是材料参数，$y$ 是弯曲坐标，$h$ 是角度测试，$\phi$ 是关于 $y$ 的二阶连续可微周期测试。令 $\rho=d\sigma/dx$，$r=\varepsilon f_\sigma$，$\mu=u^2/2+\varepsilon^2$。把空间分部积分合并为单个导数，得到
$$
 \varepsilon(\rho u^3h\phi)_t
 =\varepsilon\,\partial_x\left(B\phi+\frac{\varepsilon}{m}C f\phi'\right)
   +\rho\left(A f\phi+\varepsilon R\right),
$$
$$
 B=-3u^2hr+(6uph+2u^3h')f,\qquad C=u^2(u^2/2+3\varepsilon^2)h,
$$
$$
 A=(u^4-6p^2)h-12u^2p h'-2u^4h''.
$$
[`Cubic.spatial`、`Cubic.temporal`](../../LengthGrowth/LongChords/CubicDivergence.lean) 分别检验空间散度和时间乘积求导。`Cubic.normalized` 验证 $A=2S^2\mathcal L h$。其中角度测试的方向固定，算子中的两个系数坐标为 $u^2/(2S),p/S$。

[`Row.identity`、`Row.integrated`](../../LengthGrowth/LongChords/CubicTest.lean) 使用材料参数上的 Frenet 方程检验整圈积分中的端点抵消。余项 $R$ 是 $f^2,f,q$ 的线性组合，其系数在固定紧集上连续。`Row.gauge` 使用零均值规范，`Row.residual_size` 由此给出
$$
 \left|\int\rho R\,dx\right|\le C_1\left(1+\int\rho f^2\,dx\right).
$$
常数只依赖标架的统一界和固定测试。`Row.primitive_size` 则把带 $\varepsilon$ 的三次矩端点项控制在 $C_2\varepsilon$ 以内。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.CubicBudgetAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 250 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/CubicBudgetAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 2692 个声明，其中 1869 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
