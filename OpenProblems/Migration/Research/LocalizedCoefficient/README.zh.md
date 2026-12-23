# 缩放初值的平均值与任意阶系数差分

[`CompactFamily.coefficients` 和 `CompactFamily.mean_bound`](../../Migration/Carrier/EvenHeat/LocalizedCoefficient.lean) 适用于一个固定紧区间支撑的联合光滑族 $F(\rho,x)$，其支撑包含在 $|x|\le R$ 内。设 $0<\rho\le1$ 且 $\rho R\le\pi/2$，在一个周期上
$$
 u(q)=Z F(\rho,q/\rho).
$$
若 $u$ 延拓为光滑、周期为 $\pi$ 的实偶函数，则对预先任取的自然数 $m,P$ 有共同常数，使
$$
 |\langle u\rangle|\le C|Z|\rho,\qquad
 (1+\rho\omega_i)^{P+j}|\Delta^j a_i|\le C|Z|\rho^{j+1}
 \quad(0\le j\le m).
$$
常数不依赖 $\rho,Z$ 或 $i$，也没有对数损失。

## 每一次差分的来源

[`Regular.diff_coeff` 和 `CompactFamily.scaled_coeff`](../../Migration/Carrier/EvenHeat/RescaledTransform.lean) 将相邻频率作差化为乘上 $e^{-2iq}-1$，然后作积分换元 $q=\rho x$。定义
$$
 S(y)=\int_0^1\cos(ty)\,dt,\qquad
 e^{-2i\rho x}-1=\rho\,(-2ix)e^{-i\rho x}S(\rho x).
$$
整个右侧在 $\rho=0$ 也光滑。每次差分因此都能提取一个宽度因子，另一个来自积分换元。对固定紧区间上的函数族反复作傅里叶分部积分，即可得到[偶热解局部估计](../EvenOffTurns/README.zh.md)要求的高频衰减。

## 接续证明

[式（4.10）中两端抬升的全部估计](../LiftEstimates/README.zh.md)验证原抬升的光滑性，代入所有有理数指数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.EvenHeat.LocalizedCoefficientAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 35 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/EvenHeat/LocalizedCoefficientAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.EvenHeat` 中 294 个声明，其中 236 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
