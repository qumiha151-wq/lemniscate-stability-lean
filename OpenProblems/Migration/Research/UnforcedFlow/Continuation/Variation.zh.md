# 从初值的光滑依赖到最高点比较

这一组定理回答两个问题。改变初始闭曲线后，正物理时间的真实解是否随之光滑变化？只为判定整条曲线是否在一条水平线下方，究竟需要估计哪些点的速度？

## 结论与范围

考虑一族周期为 $2\pi$ 的光滑闭浸入 $\gamma_s$。设有正的光滑函数 $r_s$、对 $s,x$ 联合光滑且对 $x$ 周期的实角 $f_s(x)$，满足

$$
\partial_x\gamma_s(x)=r_s e^{if_s(x)}.
$$

假定基点 $\gamma_s(0)$ 随 $s$ 光滑。周期实角使转数为零。这些条件不要求嵌入，也不要求曲率小。参数 $s$ 是初值族的指标，空间参数为 $x$。固定等速参数规范，允许切向速度 $A$。

[从初值构造解族](../../../Migration/VariationTransfer.lean) 的定理 `from_launch` 给出 $X(s,t,x)$。对每个 $s$，它在所有有限时段上满足已有的 [真实轨道定义](../../../Migration/ContinuationOrbit.lean)，法向速度为 $-F$，其中 $F=\partial_\ell^2\kappa+\kappa^3/2$，$\ell$ 为弧长。位置在 $t\ge0$ 联合连续，在 $t>0$ 对三个变量联合光滑。每个正时间切片仍是正的常速浸入。这没有假设所选解随参数连续。

对已核验首段的具体初值，[原标签定理](../../../Migration/VariationActual.lean) 同时保留首段证书、全时运动、绝对平移以及正时间联合光滑性。

## 为什么能对真实解求导

1. 在权重为 $1+n^2$ 的傅里叶数据空间，用同一短时长处理开球内所有数据。记热演化为 $L$，非线性积分项为 $G$。由多线性连续性，$G$ 光滑。严格压缩使 $I-DG$ 可逆，因而由 $z-G(z)=Ld$ 得到 [局部解映射的光滑性](../../../Migration/VariationSolution.lean)。[逆映射证明](../../../Migration/VariationInverse.lean) 不需要逐阶展开隐式导数。
2. 平移角函数与解算子交换。把空间变量的变化移到初始函数上，只对光滑初值族证明平移光滑。[傅里叶提取](../../../Migration/VariationExtract.lean) 使用 $(1+n^2)/(1+n^4)$ 的可和性。结合 [有限次重启](../../../Migration/VariationHistory.lean)，可同时读出整段轨道，重启时刻也包括在内。
3. 先把函数看成取值于连续时间路径空间的光滑映射。空间微分、平均、非局部原函数和乘法保持各阶时间正则性。代回方程作 [逐阶提升](../../../Migration/VariationBootstrap.lean)，得到归一化时间内部的联合光滑性。
4. 同时恢复半径、移动基点和空间积分。[平面重建](../../../Migration/VariationPosition.lean) 保留绝对位置。物理时间满足 $dt/d\tau=R^4>0$。对任意有限观察时刻，可在给定参数附近选取 [共同归一化时段](../../../Migration/VariationCommon.lean)。再用 [逆时钟](../../../Migration/VariationTimeInverse.lean) 和 [零时刻连续性](../../../Migration/VariationClosed.lean) 回到物理时间。[全时定理](../../../Migration/VariationGlobal.lean) 通过唯一性识别所有局部选择。
5. 先对固定物理时间求初值导数，定义 $Z=\langle\partial_s X,N\rangle$。此时 [Jacobi 方程](../../../Migration/VariationJacobi.lean) 给出 $\partial_t Z=-\delta F[Z]+A\partial_\ell Z$，并得到每条轨道自身时钟下的四阶方程。这里的 $N$ 是单位法向。

## 只在最高点比较

让 $s$ 从 $a$ 增至 $b$，让观察时间 $t(s)$ 从 $0$ 变到目标时间，区间内部和右端点取正值。令 $Y_s(x)=X(s,t(s),x)$，并令 $C$ 为上界函数。两函数 $t,C$ 在闭区间连续，在 $(a,b]$ 可微。假定 $\operatorname{Im}\gamma_a(x)\le C(a)$。只需对每个 $s\in(a,b]$ 和 $Y_s$ 的每个最高点 $x$ 证明

$$
  \big(Z(s,t(s),x)-t'(s)F(Y_s)(x)\big)\operatorname{Im}N(Y_s)(x)
   \le C'(s).
$$

则 $\operatorname{Im}Y_b(x)\le C(b)$ 对全部标签成立。[有符号比较及绝对值版本](../../../Migration/VariationTransfer.lean) 允许不止一个最高点，也允许最高点跳换。绝对值版本只需 $|Z-t'F|\le C'$。

证明的关键是 [水平切线](../../../Migration/VariationTop.lean)。在最高点，变化速度的竖直分量只来自法向分量。[链式法则](../../../Migration/VariationSlope.lean) 说明观察时间变化贡献 $-t'F$。若结论失效，取充分小的 $\varepsilon>0$，在一个周期和闭参数区间上最大化

$$
  \operatorname{Im}Y_s(x)-C(s)-\varepsilon(s-a).
$$

正最大值只能在 $s>a$ 处取得。固定该处标签，左导数非负，然而导数上界是 $-\varepsilon$。[最大值引理](../../../Migration/VariationMaximum.lean) 涵盖右端点。这是对参数和空间的联合极值论证，不要求四阶流满足抛物型最大值原理。

## 如何检验具体曲线

让 $\gamma_b$ 为已核验初值的等速表示，$\gamma_a$ 为候选终点。若能给出满足上述条件的初值族和时钟，并证明最高点不等式以及 $C(b)<0$，[迁移充分条件](../../../Migration/VariationSeparation.lean) 的 `migration_of_support` 就把结论转回原始标签的全时轨道。

**还有定量缺口。** 这里没有为具体初值族证明该不等式或严格负的终点高度。光滑依赖不提供跨越奇异极限的一致误差界。已有 [七表标量复算](../Elementary/README.zh.md) 和 [两条真解的位置比较](Comparison.zh.md) 仍可独立使用。上述定理没有调用七表复算来断言具体迁移。

[本组 Lean 审计记录](VariationVerification.json) 记录各源文件摘要、入口、声明总数及公理检查。
