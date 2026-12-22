# 把法向方程写成向量方程

[`residual_normal`](../../Migration/Carrier/Comparison/VectorEquation.lean) 在四次连续可微且切向量非零的任一点，把向量误差投影到单位法向上，得到自由流原始误差。这样可以自由指定切向参数速度。令 $z=X_x$，$q=X_{xx}/z$，$w=X_{xxx}/z$。方程用下式表示，

$$
R_g=X_t+|z|^{-4}(X_{xxxx}+iz H(q,w))-gz .
$$

$H$ 的具体实多项式见 `lowerTerm`。实函数 $g$ 只改变切向速度。

## 单周期参考运动

[`Forward`](../../Migration/Carrier/Comparison/CellGauge.lean) 假设有一条向前运动的光滑正则单周期曲线，法向误差为零，每个周期的水平位移是 `step`。固定慢位置后，用当地切向量 $\zeta$ 旋转和伸缩这个解，同时把时间乘以 $|\zeta|^{-4}$。`copy_data` 核对四阶空间导数和速度的变换。`local_free` 给出使整个向量误差为零的实函数 $g$。

## 统一估计

[`frozen_speed` 和 `leading_positive`](../../Migration/Carrier/Comparison/UniformGauge.lean) 在每个固定有限时间段上分别给出速度和最高阶系数的正下界。`Smooth.uniform` 对任意子区间给出双周期系数的加权傅里叶估计。

本组从单周期解的向前延拓假设出发。它接续[已验证的末态展开](../RealizedProfile/README.zh.md)，向前延拓的存在性仍是独立步骤。

## 接续证明

[长周期参考曲线的导数误差](../ReferenceJets/README.zh.md)给出任意阶导数的误差和统一正速度下界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Comparison.UniformGaugeAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 754 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Comparison/UniformGaugeAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Comparison` 中 128 个声明，其中 87 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
