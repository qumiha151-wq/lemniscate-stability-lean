# 从一个偏差量判断自由弹性流是否趋圆

[英文证明](Roundness.tex) · [四页中文导读](Guide.zh.tex) · [等价判据](../../LengthGrowth/Threshold/Theorem.lean) · [复算步骤](README.md) · [核验记录](verification.json)

在一条全时间光滑的闭曲线自由弹性流上，令 $E=\tfrac12\int k^2\,ds$，$K=\int k\,ds=2\pi n$，$U=2EL$，$r=\sqrt U/L$，$B_n=K^2+8\pi+12\sqrt{1+16n^2}$。利用偏差 $U-K^2=L\int (k-K/L)^2\,ds$，得到以下六个等价条件。

1. $U\to K^2$。
2. $n\ne0$，某一时刻 $U\le B_n$。
3. $n\ne0$，$\limsup 32tE^4<B_n^2$。
4. $32tE^4\to K^4$。
5. 从某个时刻起，每一刻至少满足 $\min k\ge-7r/8$ 和 $\max k\le7r/8$ 中的一条。可以换边。
6. 从某个时刻起，曲率始终严格为正，或始终严格为负。

## 趋圆时能控制什么

从任一条件都能推出 $K\ne0$。长度和耗散的精确极限为 $L^4/t\to2K^4$ 和 $L^5\int F^2\,ds\to K^6/4$。位置、切向、曲率和曲率的弧长导数都有一致误差估计。还得到

$$
\sup_u\left|\frac{\|X(t,u)\|^4}{t}-2\right|\longrightarrow0.
$$

这里用事先固定的原点。关键是带符号的一阶矩 $M=\int Xk\,ds$ 满足 $M'=-2\int k(F-a)N\,ds$，其中每个时刻可以自由选择常数 $a$。取成相应圆的力，就能控制漂移。见[矩的演化](../../LengthGrowth/Threshold/Moment.lean)和[位置极限](../../LengthGrowth/Threshold/Center.lean)。

## 不满足这些条件时

记 $\mathcal A$ 为同一时刻曲线上既有 $k<-7r/8$ 又有 $k>7r/8$ 的时刻集合。以 $d\tau=r^4dt$ 计时，该集合占比的下极限严格为正。零转数曲线必属此情形，下界为 $59/8251$。此处计算的是真实时刻集合的加权积分，结论不能直接改成普通时间占比。见[时间估计](../../LengthGrowth/Threshold/Excursions.lean)。

## 核验范围

非零转数的单时刻条件调用[既有估计](../../LengthGrowth/ActualFlow/NashSharp.lean)。这个项目独立于自相似分类、质心逃逸和迁移验证。182 个模块经过检查，内核重放了 2481 个安全声明。旧依赖有一个编译器生成的递归辅助项，已在重放前排除，逻辑定义和所有定理证明均核验。没有引入项目公理。命名空间审计覆盖 2296 个声明，其中本组 415 个。

非圆分支的全部极限形状仍需研究。原论文关于长度增长是否能超过四次根量级的存在性问题另有反例。
