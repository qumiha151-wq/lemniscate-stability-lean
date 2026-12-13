# 用一个模平方证明整个参考终点的高度界

**已经证明的具体结论。** 取末段存档的原始转角 $\theta$，记 $p=2\pi$，在一个周期内用横线表示参数平均。闭合、归一化并居中后的纵坐标为

$$
Y_\theta(x)=\int_0^x(\sin\theta(u)-\overline{\sin\theta})\,du,\qquad
H_\theta(x)=Y_\theta(x)-\overline{Y_\theta}.
$$

对写进 Lean 的完整 $\theta$，有

$$
\boxed{ H_\theta(x)\ge -0.088598\qquad (x\in\mathbb R). }
$$

[FactorFinal.lean](../../../Migration/FactorFinal.lean) 中的 `archived_minimum` 只取一个任意实数 $x$，没有误差表、网格点或演化方程方面的前提。这里取的是参数平均，闭合修正后它与弧长平均一般不同。实际曲线在给定时刻的中心和尺度仍需另外控制。

若原坐标下的垂直中心 $c\ge1.04691$，且 $0\le\rho\le9.19711$，则

$$
 c+\rho H_\theta(x) \ge 1.04691-9.19711\cdot0.088598
 =0.23206444822>0.232064.
$$

因此绕原点转半圈、纵向再平移 $9/40$ 后，参考终点全在 $y<-0.007064$。新的[迁移充分条件](../../../Migration/FactorRoute.lean)采用了这种坐标变换，保留尺度和平均高度的假设，以及参考转角与已核验数据的对应关系。前一版[判据](Label.zh.md)中的 2048 个节点条件均已去掉。

## 1. 从模平方到全周期的界

若 $A$ 是一个非负可微周期函数，且

$$
\left|A'-\sin\theta\right|\le\varepsilon,\qquad \overline A\le B,
$$

则 $H_\theta\ge -B-p\varepsilon$。事实上，令 $F=A-H_\theta$。导数 $F'$ 等于某个常数加上绝对值不超过 $\varepsilon$ 的误差。将任意点到左右两端的积分不等式按距离加权相加，常数项消去，得 $|F(x)-F(0)|\le p\varepsilon/2$。两个任意点相减，再对其中一点取平均，得到 $F(x)\le\overline F+p\varepsilon=\overline A+p\varepsilon$。最后使用 $A\ge0$。

这里 $B=0.088591$，$\varepsilon=10^{-6}$，$p<7$。Lean 内部使用反向角 $f=\theta+\pi$，相应的误差写为 $|A'+\sin f|$。

[消去常斜率](../../../Migration/FactorClosure.lean) · [从平均值到点值](../../../Migration/FactorMean.lean) · [中心化原函数](../../../Migration/FactorProfile.lean)

## 2. 怎样找出非负函数

令 $z=e^{ix}$。取一个 64 次复多项式 $Z(z)$，直接令 $A=|Z|^2$。这使非负性自动成立，平均值等于各个系数的模平方之和。只要导数接近 $\sin\theta$，就不必逐点搜索最小值。

候选多项式通过数值谱分解找到。先求 $\sin\theta$ 的近似原函数，去掉常数项，加上略大于所需补偿的常数 $0.08859$。对所得的正三角多项式取对数，保留正频率及一半的常数项，取指数，截到 64 次，把系数舍入到 $2^{-50}$ 的整数倍。这个步骤只提供候选系数。证明既不假设数值分解正确，也不需要对数与指数的离散傅里叶变换误差界。

[任意有限频率集](../../../Migration/FactorSquare.lean) · [卷积和频差](../../../Migration/FactorConvolution.lean) · [平方积分](../../../Migration/FactorParseval.lean) · [有重复频率的系数表](../../../Migration/FactorSignal.lean)

## 3. 把三角函数的精度改为一阶方程的残差

设 $q$ 为原始角度的 44 阶实三角近似，$W$ 为频率在 $[-64,64]$ 的复三角多项式。用 $\ell^1$ 系数和与原点的有限泰勒估计验证四项不等式。

| 量 | 经过 Lean 核验的上界 |
| --- | ---: |
| $\|\theta-q\|_\infty$ | $10^{-7}$ |
| $|W(0)-e^{iq(0)}|$ | $10^{-7}$ |
| $\|W'-iq'W\|_\infty$ | $10^{-7}$ |
| $\|A'-\operatorname{Im}W\|_\infty$ | $10^{-7}$ |

关键是在单位圆上旋转不改变向量长度。直接求导

$$
 (e^{-iq}W)'=e^{-iq}(W'-iq'W)
$$

并从零积分到 $x\in[0,p]$。得到 $\|W-e^{iq}\|_\infty\le(1+p)10^{-7}$，没有随 $\|q'\|_\infty$ 指数增长的因子。再用正弦函数的 Lipschitz 常数为 1，得到 $|A'-\sin\theta|\le (3+p)10^{-7}<10^{-6}$。

[原点](../../../Migration/FactorStart.lean) · [旋转误差](../../../Migration/FactorTransport.lean) · [残差换算](../../../Migration/FactorResidual.lean) · [完整转角与具体平方](../../../Migration/FactorEnd.lean)

## 4. 计算边界和复现

取 $D=2^{50}$，整数系数信号分别记作 $G=Dq,\ W_0=DW,\ Z_0=DZ,\ A_0=D^2 A$。Lean 检查 $G$ 为实值、$A_0=Z_0\overline{Z_0}$，以及两条完整的整数系数恒等式

$$
 R=D W_0'-iG'W_0,\qquad
 V=2iA_0'-D(W_0-\overline{W_0}).
$$

把每个复系数实部和虚部的绝对值逐项相加，$R/(D^2)$ 和 $V/(2D^2)$ 都通过 $10^{-7}$ 的门槛。完整转角与 $q$ 的差用以 $2^{176}$ 为分母的整数表保留。多项式相等性用同一整数基数打包核验，另证系数界保证打包不产生歧义。[整数打包](../../../Migration/FactorPacking.lean) · [共轭与均值](../../../Migration/FactorMirror.lean) · [恒等式](../../../Migration/FactorIdentities.lean) · [内核检查](../../../Migration/FactorChecks.lean)

[数据文件](factor_witness.json) 保留两层存档的末端系数、原始文件 SHA-256 和候选整数系数。两个散列与[早期独立端点复算记录](../EndpointQuadrature/integer_endpoint_profile.json)的末段一致。在本目录运行 `python factor_replay.py`，仅用标准库即可由这些系数重建两份 Lean 数据文件并逐字节比较。给出原始存档目录时，`python factor_replay.py --archive PATH` 还会核对两个原文件的散列及全部末端复数分量。

[数据生成器](factor_replay.py) · [主体数据](../../../Migration/FactorData.lean) · [精确余项](../../../Migration/FactorTail.lean) · [项目公理审计](FactorVerification.json)

核验分为两层。Lean 内核处理嵌入系数及其所定义的曲线。存档读取和字节一致性由外部脚本检查。将该曲线确定为一整条合格参考路径的末端、验证物理中心与尺度、证明沿程的形状界、法向残差和真实轨道的二阶矩阵条件，仍有待完成。
