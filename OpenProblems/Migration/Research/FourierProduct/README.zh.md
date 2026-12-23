# 连续傅里叶密度的乘法

[`Represents.mul`](../../Migration/Carrier/TimeAlgebra/FourierProduct.lean) 处理整条时间轴上有连续密度的场。若 $U$ 和 $V$ 分别反演到 $e^{-\alpha t}f(t,q)$、$e^{-\beta t}g(t,q)$，且
$$
 |U|\le A E_K,\qquad |V|\le B\,\mu^\ell E_K,
$$
那么 $N\ge2$、$K\ge2$、$\ell\in\{0,1,2\}$ 时，乘积密度
$$
 P(\xi,q)=\frac{1}{2\pi}\int_{\mathbb R}U(\xi-\eta,q)V(\eta,q)\,d\eta
$$
关于时间频率和角度联合连续，逐点反演恰好给出 $e^{-(\alpha+\beta)t}fg$。由[卷积估计](../EnvelopeConvolution/README.zh.md)得到
$$
 |P(\xi,q)|\le 2^{K+2}\,16\log N\, A B \,\mu(\xi)^\ell E_K(\xi).
$$

`product_integrable` 验证换序所用的绝对可积性。`inverse_combine` 保留了角频率变换的归一化因子。这里的结论针对具有上述连续密度的场，足够用于反射热解的乘积。

## 接续证明

[热模态乘积的无对数估计](../HeatIntegral/README.zh.md)按热衰减率逐项缩放频率，得到独立于大参数的积分常数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeAlgebra.FourierProductAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 6 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeAlgebra/FourierProductAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeAlgebra` 中 52 个声明，其中 40 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
