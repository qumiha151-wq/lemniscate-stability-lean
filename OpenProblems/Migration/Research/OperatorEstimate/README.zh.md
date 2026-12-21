# 完整线性算子的一致差值估计

[`Control.operator_bound`](../../Migration/Carrier/OperatorEstimate.lean)比较长时间近似解上的加权线性算子和[固定慢变量时的算子](../FrozenVariation/README.zh.md)。设 $e=1/n$。用 $\mathcal A_e$ 表示五个复数输入的实微分，$\mathcal A_0$ 表示在 $(Z,0,0,0,0)$ 的同一微分。

## 一个系数同时控制全部方向

在[长时间近似解](../LongApproximation/README.zh.md)的条件下，存在 $\delta>0$，在 $|e|\le\delta$ 的完整时间区间上，

$$
 \mathcal A_e-\mathcal A_0=e\,R(e,x,t,a),\qquad
 \|\mathcal A_e-\mathcal A_0\|_{\rm op}\le C|e|.
$$

[`Control.jac_coefficient`](../../Migration/Carrier/OperatorEstimate.lean)给出光滑的实线性映射值函数 $R$。它在一个周期方块上有各阶联合导数界，步长非零时分别关于两种相位周期。限制到 $a=ex$，对任意位置扰动 $H$，右侧再乘以 $\|(W,W_x,W_{xx},W_{xxx},H_\tau)\|$ 就控制了两算子作用于该扰动的差，其中 $W=H_x\overline{T_0}$。

## 为什么求导保留小参数

[几何输入](../../Migration/Carrier/TrackFields.lean)在冻结值之外恰好有一个 $e$ 因子。先给两组输入加上相同的任意向量 $q$。在分母非零处，[四则运算](../../Migration/Carrier/DifferenceAlgebra.lean)和[实线性映射](../../Migration/Carrier/SmoothDifference.lean)都保留光滑差商。故[两边的非线性表达式之差](../../Migration/Carrier/LawDifference.lean)也带有 $e$ 因子，并且商对 $q$ 联合光滑。

对 $q$ 在零点取[偏微分](../../Migration/Carrier/DifferenceDerivative.lean)，$e$ 保持不变。得到[完整微分之差](../../Migration/Carrier/JacobianDifference.lean)的因子分解。这一论证不需要用 $1/e$ 定义零点的商。

此处的范数是有限维线性映射的算子范数。下一步还需精确识别平移方向的低阶项，才能用于带傅里叶权重的长时间反演。

## 接续证明

[平移方向的低阶项和二次误差](../TranslationColumns/README.zh.md)精确分离平移方向中需要额外一个小因子的项。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.OperatorEstimateAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 100 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/OperatorEstimateAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Modulation` 中 689 个声明，其中 524 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
