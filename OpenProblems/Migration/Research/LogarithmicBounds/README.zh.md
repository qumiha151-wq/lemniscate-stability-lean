# 对数厚度的阶乘估计与双参数复解析性

[`Params.fixed_bound`、`Params.log_bound` 和 `Params.analytic`](../../Migration/Carrier/MovingDensity/LogarithmicBounds.lean) 给出原稿 `2 末尾参数估计的显式加强。记 $L=213820\,C_{\rm height}\,\mathrm{cost}(d)$，即零阶逆估计中的因子，满足 $L\ge1$。基点的频率和厚度满足 $\Re\omega=1/2$、$0<d\le1/200000000$。

## 固定输入

若输入范数至多为 $N$，则对每个 $j\ge0$，
$$
 \left\|\left.\partial_t^j A(de^t,\omega)^{-1} f\right|_{t=0}\right\|_{\rm sol}
 \le j!\,16^j L^{j+1}N .
$$
这里使用[完整七项加权范数](../WeightPreservation/README.zh.md)，包含空间二阶导数和转弯点的连续商。由于 $L$ 只含一次对数，厚度损失为 $j+1$ 次对数。两个参数的联合复解析性在算子范数下成立，尤其给出沿频率线的连续性。

## 输入也随厚度变化

若到第 $j$ 阶为止，数据曲线在零点的第 $k$ 阶导数按基点权重至多为 $k! A^k N$，取 $B\ge \max(4A,16L)$，则解的第 $j$ 阶导数至多为 $j! B^j L N$。只需要输入在零点光滑并满足这些有限阶估计。

## 归纳中的常数

[三角递推](../LogEquation/README.zh.md)的两组低阶项都可用 $\binom ji (j-i)!\le j!$ 处理。提取目标上界后，每组所占比例至多 $2\sum_{i\ge1}8^{-i}=2/7$。正阶的原始输入至多占 $1/4$，三项合计小于一。因此不需要为每个导数阶数重新选择常数。

## 接续证明

[变化权重的相对估计](../WeightFactors/README.zh.md)验证标量因子的阶乘界，同时证明在数据空间中乘除半径的光滑性。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.MovingDensity.LogarithmicBoundsAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 32 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/MovingDensity/LogarithmicBoundsAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.MovingDensity` 中 386 个声明，其中 250 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
