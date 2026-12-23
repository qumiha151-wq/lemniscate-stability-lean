# 第 3 节的时间卷积估计

[`convolution`](../../Migration/Carrier/TimeAlgebra/EnvelopeConvolution.lean) 证明对 $N\ge2$、$K\ge1$ 和 $\ell\in\{0,1,2\}$，
$$
 E_K * (\mu^\ell E_K)(\xi)\le 2^{K+2}\,16\log N\,\mu(\xi)^\ell E_K(\xi).
$$
其中 $\mu(x)=\sqrt{1+|x|}$，$E_K(x)=(1+|x|)^{-1}(1+|x|/N^2)^{-K}$。卷积对每个输出频率都绝对收敛。

## 只分两种情况

令 $x+y=\xi$。若 $2|y|\ge|\xi|$，利用 $\mu(y)^\ell E_K(y)$ 的分母直接比较到输出频率，留下 $E_K(x)$ 可积。否则 $2|x|\ge|\xi|$ 且 $\mu(y)\le\mu(\xi)$，将 $E_K(x)$ 比较到输出频率，留下 $E_K(y)$ 可积。这就将三种阶数归结到同一个积分，无需单独估计远处的尾项。

`integral_one` 和 `mass` 给出
$$
 \int_{\mathbb R}E_K\le\int_{\mathbb R}E_1
 =\frac{4N^2}{N^2-1}\log N\le 8\log N .
$$
这些结果为时间乘积的连续密度估计提供了常数。

## 接续证明

[连续傅里叶密度的乘法](../FourierProduct/README.zh.md)验证绝对换序、联合连续、精确反演与零阶乘子在各权阶上的作用。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeAlgebra.EnvelopeConvolutionAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 5 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeAlgebra/EnvelopeConvolutionAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeAlgebra` 中 25 个声明，其中 22 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
