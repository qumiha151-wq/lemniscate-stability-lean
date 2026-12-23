# 把随时间变化的算子合成为一个频谱

[`from_slices`、`sweep_formula`、`sweep_joint` 和 `sweep_estimate`](../../Migration/Carrier/TimeSynthesis/JointSynthesis.lean) 把[单个频率的核估计](../HeatKernels/README.zh.md)接到[全频率合成](../ExactSuperposition/README.zh.md)。

令 $F(\eta,q,\delta)$ 为输入频率 $\eta$、角度 $q$ 和厚度 $\delta$ 对应的输出。取实际厚度 $d(t)$ 及其两端的共同极限 $l$。新频谱由两项组成。

$$
 V(\xi,q)=F(\xi,q,l)+\frac1{2\pi}\int_{\mathbb R}
 \mathcal F_t [F(\eta,q,d(t))-F(\eta,q,l)](\xi-\eta)\,d\eta .
$$

## 逐点等式

假设关于对数厚度的各阶导数满足 `Admits` 给出的界，振幅为 $A X(\eta)$，其中 $0\le X\le1$ 可积。每个固定厚度下，输出对频率和角度联合连续。若厚度满足 `Parameters.Control` 且 $J\ge49$、$n\ge2$，则 $V$ 对两个变量联合连续，对频率可积，并且在每个时刻、每个角度有

$$
 \mathcal F^{-1} V(t,q)=
 \frac1{2\pi}\int_{\mathbb R}e^{it\eta} F(\eta,q,d(t))\,d\eta .
$$

证明先用共同极限处的差控制时间积分，再用可积的 $X$ 控制输入频率积分。这避免了对不同角度分别选取零测例外集。角度可换成任意第一可数拓扑空间中的参数。

## 权重

取 $X=\mu^\ell E_k$，$0\le\ell\le2$ 为整数，$k\ge2$，$J\ge k+48$。[时间频率权重](../TransferEstimates/README.zh.md)给出 $|V(\xi,q)|\le C\mu^\ell E_k(\xi)$，常数在 `cost` 中明列。

## 接续证明

[七个输出的时变频谱](../FieldSynthesis/README.zh.md)把频率直线上的连续算子作用到五项数据，得到两套七个输出的逐点逆变换和共同权重界。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.TimeSynthesis.JointSynthesisAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 161 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/TimeSynthesis/JointSynthesisAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.TimeSynthesis` 中 361 个声明，其中 237 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
