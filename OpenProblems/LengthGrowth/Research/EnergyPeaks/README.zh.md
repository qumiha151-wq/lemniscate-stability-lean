# 六拐点解的弯曲能量与最大曲率

[`six_energy`](../../LengthGrowth/Inflections/SixEnergy.lean) 将 [六拐点解](../SixFlow/README.zh.md) 与 [第三部分第七节](../RotatingFront/AllTurning.md) 的三个极限放在同一条光滑全时流上。这一结论适用于转数为零的构造。一般指定转数的双端演化仍待完成。

记 $L$ 为实际长度，$E=\frac12\int k^2\,ds$ 为实际弯曲能量，$\rho=(1+2t)^{1/4}$。令 $U$ 为构造所用的旋转剖面，$\omega$ 为其频率。[$\mathrm{EnergyLaws}$](../../LengthGrowth/Inflections/PhysicalLaws.lean) 证明

$$
\frac{\rho E}{\log t}\to\omega,\qquad
\frac{2LE}{(\log t)^2}\to 4\omega^2,\qquad
\rho\max|k|\to\max_{\mathbb R}|U|>\frac75 .
$$

## 两个常数项的差

选取正的时间平移 $b$ 后，精确尺度为 $r=(e^2+2(t+b))^{1/4}$。存在同一个常数 $d$ 使得

$$
\frac{L}{2r}-\omega\log t\to d,\qquad
rE-\omega\log t\to d+2\int_0^\infty (U(s)^2-1)\,ds .
$$

1. [尾部估计](../../LengthGrowth/Inflections/BendingTail.lean)给出绝对可积性。[截断误差](../../LengthGrowth/Inflections/BendingOffset.lean)乘以归一化弧长后仍趋于零。
2. [四段拼接](../../LengthGrowth/Inflections/FourMoments.lean)和[材料坐标换元](../../LengthGrowth/Inflections/PhysicalEnergy.lean)把实际能量精确归结为四分之一弧上的二次积分。[对数时钟](../../LengthGrowth/Inflections/BendingClock.lean)给出[常数项与能量主项](../../LengthGrowth/Inflections/BendingAsymptotic.lean)，进而得到[乘积极限](../../LengthGrowth/Inflections/EnergyProduct.lean)。
3. [剖面峰值](../../LengthGrowth/Inflections/BendPeak.lean)由初始斜率和力的上界推出。若前一个弧长单位上始终有 $|U|\le7/5$，则 $U''\le39/20$，两次积分即得 $U(1)<-7/5$。再用尾部衰减，可将全局最大值定位在 $[0,112]$ 内。
4. [最大值的取到](../../LengthGrowth/Inflections/PeakQuarter.lean)用到材料重标记覆盖整个周期。一旦四分之一弧的归一化长度超过 $112$，在剖面峰值点与实际峰值点各比较一次，就得到[双向误差界与极限](../../LengthGrowth/Inflections/PeakAsymptotic.lean)。

## 接续证明

[同一条曲线上的弧长分布](../AllTests/README.zh.md)补齐第七节在转数为零时的有界性和连续检验函数极限。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.Inflections.EnergyPeaksAudit`。本组 13 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 783 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/Inflections/EnergyPeaksAudit.lean)覆盖本次导入的 `LengthGrowth` 中 8404 个声明，其中 6330 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
