# 五个乘积的加权空间估计

[`Gauge.gain_terms`](../../LengthGrowth/TwoEnds/ProductLoad.lean) 将[五个系数](../FiveCoefficients/README.zh.md)乘到实际线性解的各阶空间导数上，得到加权曲率空间中的实值受迫项 $M(x)$。当 $r=e^{-R/1024}$ 且 $\|x\|,\|y\|\le r$ 时，

$$
 M(0)=0,\qquad \|M(x)-M(y)\|\le B R^2r\|x-y\|.
$$

这里尚未加入中心项 $K'Q$。最高阶导数只用加权 $L^2$ 范数。

## 乘法的定义域

[延拓](../../LengthGrowth/TwoEnds/ClampedRows.lean)把系数的时间变量改为 $\max(t,0)$，空间变量限制在 $[0,L]$ 内，超出区间时取最近的端点值。这给出整个半轴上的连续有界乘子。线性解的各阶导数本身在臂外为零。[`terms_value`](../../LengthGrowth/TwoEnds/ProductLoad.lean) 验证在臂内几乎处处得到原来的乘积之和。

## 差值的两项

对系数 $f,g$ 和导数 $p,q$ 使用 $fp-gq=f(p-q)+(f-g)q$。[`act_difference`](../../LengthGrowth/TwoEnds/MultiplierDifference.lean) 在加权空间中证明这一等式对应的范数界。第一项使用原系数和导数差，第二项使用系数差和原导数。

[单个乘积](../../LengthGrowth/TwoEnds/JetDifferences.lean)中，令 $m=\sqrt R\,r$，系数至多 $O(Rm)$，导数的差至多 $O(\sqrt R\|x-y\|)$。两项由此都得到 $O(R^2 r\|x-y\|)$。[`Gain.add`](../../LengthGrowth/TwoEnds/ControlLoads.lean) 将它们相加并保留实值性和零输入性质。

## 接续证明

[式 (7) 的完整固定点](../EquationSeven/README.zh.md)加入中心项并同时满足三行方程。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.WeightedProductsAudit`。本组 8 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1050 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/WeightedProductsAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 2914 个声明，其中 2042 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
