# 半轴线性化算子的紧扰动

[主定理](../../LengthGrowth/ActualFlow/RowsPerturbation.lean) `exists_compact_perturbation` 不要求输入轮廓、数值表或算子假设。它给出[上一阶段](StationaryFront.md)的定态轮廓 $U$，转速 $0<\omega<1/8$ 及复线性紧算子 $K:D\to H$。其中

$$
 H=L^2((0,\infty);\mathbb C),\qquad
 D=\{v\in H^4(0,\infty):v(0)=v''(0)=0\}.
$$

在这个定义域上，令

$$
 A_\infty v=-v^{(4)}-\tfrac52v''-2v-\omega v',\qquad A=A_\infty+K.
$$

对每个满足上述条件的实值 $C^4$ 扰动，Lean 验证了 $Av$ 在几乎处处等于 $\mathcal B(U+tv)$ 在 $t=0$ 的方向导数。对任意 $v\in D$ 还有

$$
 \|Kv\|_2\le C(\|v\|_2+\|v'\|_2+\|v''\|_2).
$$

## 从等价类到边界值

[定义域](../../LengthGrowth/ActualFlow/RowsDomain.lean)采用五个 $L^2$ 等价类，范数取各阶范数的最大值。每对相邻分量 $(f,g)$ 都要求 $f$ 几乎处处等于

$$
 R(f,g)(s)=\int_0^1\big(f(x)-\int_0^xg(r)\,dr\big)\,dx+\int_0^s g(r)\,dr.
$$

这是用局部绝对连续代表写出的 Sobolev 定义。逐点求值是连续泛函，取收敛子列得到上述相容条件的闭性。边界值通过 $R$ 取得。[导数唯一性](../../LengthGrowth/ActualFlow/RowsUnique.lean)保证零阶分量决定整个五元组。[光滑函数的嵌入](../../LengthGrowth/ActualFlow/RowsEmbedding.lean)在原点也恢复准确取值。这里直接采用积分定义，未另行建立与分布导数库的等价定理。

## 一条引理处理四项

若 $R_s\in E^*$ 强可测且 $\int\|R_s\|^2\,ds<\infty$，则 $Tv(s)=R_sv$ 定义紧算子 $E\to L^2$。简单函数给出有限秩算子，误差的算子范数至多为泛函族的 $L^2$ 误差。见[算子范数](../../LengthGrowth/ActualFlow/RowsApply.lean)和[紧性](../../LengthGrowth/ActualFlow/RowsCompact.lean)。

对 $0\le j\le2$，令 $E_s v=v^{(j)}(s)$。从积分公式和单位区间平均值得到 $\|E_s\|\le2$，并且 $\|E_t-E_s\|\le\sqrt{|t-s|}$。所以 $c_j(s)E_s$ 是平方可积的连续泛函族，三个[局部项](../../LengthGrowth/ActualFlow/RowsTerms.lean)同时得到紧性。

第四项是以

$$
 k(s,r)=-2U'(s)(U''(r)+U(r)^3)\,\mathbf1_{\{0<r<s\}}
$$

为核的积分算子。用[核的切片](../../LengthGrowth/ActualFlow/RowsKernel.lean)构造 $R_sv=\int k(s,r)v(r)\,dr$，再用[同一条紧性定理](../../LengthGrowth/ActualFlow/RowsIntegral.lean)。对一般可测空间，证明提取一个由可数个集合生成的子 $\sigma$ 代数来验证强可测性。它无需假设整个 $L^2$ 空间可分。

## Scope of the verification

The main theorem builds the stationary profile and the complex operator on the closed half-line graph. It proves compactness, an estimate involving only the first three components, the full action including the triangular integral, and pointwise differentiation on real classical inputs almost everywhere. The derivative is taken with respect to the perturbation parameter at a fixed spatial point. No claim of Fréchet differentiability in a function space is used here.

[Resolvent identities](../../LengthGrowth/ActualFlow/RowsResolvent.lean) give the drift correction and a further perturbation bound conditional on an inverse and its estimates. The present result covers the compactness step in [Section 2](LogarithmicClosedFlow.md). Constructing closed evolving curves requires additional arguments on moving intervals.

[Verification record](CompactPerturbationVerification.json)
