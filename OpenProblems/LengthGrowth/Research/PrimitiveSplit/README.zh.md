# 移动坐标下原函数的精确分解

[`Wing.split`](../../LengthGrowth/TwoEnds/ArmFlux.lean) 和 [`Wing.core_product`](../../LengthGrowth/TwoEnds/ArmFeedback.lean) 给出式 (7) 中非局部项的两个恒等式。长度位移记为 $b$，正端剖面为 $K$，扰动为 $v$，$w=v_x$。左臂先按[双端约定](../EveryTime/README.zh.md)变换方向。

## 坐标

取 $\rho=1-\chi$，$s=x+b\rho(x/L)$，$J=s_x=1+z$。当 $|b|\|\chi'\|_\infty$ 足够小且 $L\ge1$ 时，$J\ge1/2$。[坐标定理](../../LengthGrowth/TwoEnds/ChartEnds.lean)证明这一严格递增的映射把 $[0,L]$ 映满 $[0,L+b]$。在 $x\le 11L/20$ 上有 $s=x$。当 $z\ne0$ 时 $K=1$ 且 $K'=0$。

## 两种余项

写 $G_b(K+v)=G[K]+\mathcal G_K v+Q+T$。式 (2) 的线性项来自[分部积分](../../LengthGrowth/TwoEnds/FluxLinear.lean)，保留 $-K'(0)v(0)$。其余两项是

$$
\begin{aligned}
Q(x)&=-v(x)w(x)+v(0)w(0)\\
 &\quad+\int_0^x\left[\frac{w^2}{J}
       -Jv^2\left(3K^2+2Kv+\frac{v^2}{2}\right)\right]\,dr,\\
T(x)&=(1-J^{-1})(K+v)w\big|_x-2\int_0^x zv\,dr.
\end{aligned}
$$

[`Chart.identity`](../../LengthGrowth/TwoEnds/FluxIdentity.lean) 验证等式，只需 $v,w$ 连续且在内部满足导数关系。$Q$ 的每一项至少含两个曲率扰动因子。$T$ 在 $[0,11L/20]$ 上为零，区间外 $K'=0$，故 [`Chart.isolated`](../../LengthGrowth/TwoEnds/FluxSupports.lean) 给出

$$
 K'R_G=K'Q .
$$

这一消失性质使乘上 $K'$ 的项保留两个时间衰减因子，即使 $b$ 趋于非零常数也成立。

## 代回长度方程

在端点，[线性部分](../../LengthGrowth/TwoEnds/FluxTrace.lean)等于相应速度泛函的负值。定义

$$
p=-G[K](L)-\omega-\mathcal G_Kv(L)-Q(L)-T(L).
$$

[`Wing.predicted_eq` 与 `Wing.predicted_split`](../../LengthGrowth/TwoEnds/ArmFeedback.lean) 分别证明 $p=-G_b(K+v)(L)-\omega$ 和与加权速度输入的精确换算。式 (7) 第二行要求 $b'=p$，因而在第一行的坐标速度中可以直接代入 $p$。这里证明的是代入公式，解的存在还需余项估计和压缩论证。

## 接续证明

[一致差值估计](../CoordinateBounds/README.zh.md)控制雅可比及其逆的各次幂。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.PrimitiveSplitAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1009 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/PrimitiveSplitAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 2512 个声明，其中 1745 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
