# 两个固定频率恢复全部平移分量

[`Samples.complete`](../../Migration/Carrier/TwoModes/TranslationInput.lean) 给出中心频带的精确分解。令 $X_l,Y_l$ 为平稳波单位法向量两个坐标的傅里叶系数，$Q_0$ 为去掉雅可比算子零特征空间的投影。每个慢频率 $m$ 都有

$$
f_{m,l}=X_l\,p_m+Y_l\,q_m+(Q_0 f_m)_l.
$$

[`Samples.input_bound`](../../Migration/Carrier/TwoModes/TranslationInput.lean) 控制两列 $p,q$ 送入宏观右逆时的绝对和。上界只依赖固定波、所选频率和空间权重阶数。提取是线性的，并与时间变量上的连续线性映射交换。

## 为什么两个频率足够

[`independent` 和 `some_minor`](../../Migration/Carrier/TwoModes/TranslationSamples.lean) 利用物理平面上两个法向分量的正交积分和傅里叶唯一性，证明两个系数序列线性无关。因此存在一对固定整数 $r,s$，使得

$$
X_rY_s-X_sY_r\ne0.
$$

先取出差值 $h=f_m-Q_0f_m$。只需读取 $h_r,h_s$，就可以用上述二阶行列式求出 $p_m,q_m$。这两个样本取自**去掉互补投影后的差值**。对未分解的任意输入，单看两个频率并不足以确定平移分量。

[`parts_sum` 和 `Samples.recover`](../../Migration/Carrier/TwoModes/TranslationSamples.lean) 对零特征空间的绝对收敛展开应用同一个恢复公式。指数集合无须排序，也无须为每个特征函数选择统一符号。证明适用于任意完备复赋范空间，因此包含连续路径和时间 $L^1$ 等价类。

## 接续证明

[物理时间中的平移方程](../TranslationSolver/README.zh.md)对微观投影去掉的两个方向建立精确的宏观方程和统一上界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TwoModes.TranslationInputAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 425 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TwoModes/TranslationInputAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TwoModes` 中 81 个声明，其中 52 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
