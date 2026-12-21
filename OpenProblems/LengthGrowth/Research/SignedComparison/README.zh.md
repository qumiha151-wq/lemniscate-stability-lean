# 有符号区间上的两条截断估计

[`Cut.estimates`](../../LengthGrowth/TwoEnds/BothEstimates.lean) 在手稿使用的同一区间上合并了[式 (3)](../RotatingFront/AllTurning.md) 的两个估计。设 $R>2$，$m,l\ge R/2$，$I=[-m,l]$。对满足 `Matching.Front` 的轮廓 $U$，存在统一的 $C>0$ 使得

$$
\begin{aligned}
\|\mathcal B(K)-K_\tau\|_{L^2(I)}
 +\max\{|G[K](l)+\omega|, |G[K](-m)-\omega|\}
 &\le C e^{-R/512},\\
\|(D\mathcal B(K)-D\mathcal B(U))v\|_{L^2(I)}
 &\le C e^{-R/512}\|v\|_{H^2(I)} .
\end{aligned}
$$

第一行沿用[残差与速度](../SignedEstimate/README.zh.md)。第二行的[有符号区间定理](../../LengthGrowth/TwoEnds/SignedOperator.lean)对任意 $C^2$ 实函数 $v$ 成立。两项中相同的四阶导数在作差时抵消。$H^2(I)$ 范数是零、一、二阶导数的平方积分之和开根号。这里给出经典函数的积分不等式，[空间算子版本](../OperatorEstimate/README.zh.md)另给出对三个任意 $L^2$ 分量的有界延拓。

## 从单侧到整段

- [区间数据](../../LengthGrowth/TwoEnds/IntervalData.lean)分别给函数及其前两阶导数补零。原点值由首个单位区间上的微积分基本定理恢复。
- [反射公式](../../LengthGrowth/TwoEnds/ReflectedVariation.lean)将轮廓变成 $-K(-x)$，扰动变成 $v(-x)$，并逐项核对积分和原点项。
- [平方积分分解](../../LengthGrowth/TwoEnds/OrthogonalCost.lean)让两侧共用原来的算子界。把两个估计平方相加再开根号，常数保持不变。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.SignedComparisonAudit`。本组 9 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 912 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/SignedComparisonAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 1448 个声明，其中 1072 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
