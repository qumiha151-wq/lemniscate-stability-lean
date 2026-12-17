# 任意维自由弹性流的长度增长与能量衰减

[五页中文导读源稿](Guide.zh.tex) · [十四页英文证明源稿](Scale.tex) · [Lean 总入口](../../LengthGrowth/Scale/Theorem.lean) · [核验记录](verification.json)

## 任何全时间光滑解都满足什么？

无论初始闭曲线多么弯曲、是否有自交，只要自由弹性流一直光滑存在，就有

$$
 E(t)\longrightarrow0,\qquad
 \operatorname{diam}X(t)\longrightarrow\infty,\qquad
 L(t)\longrightarrow\infty,\qquad
 L(t)/\sqrt t\longrightarrow0 .
$$

这里 $E=\tfrac12\int |K|^2\,ds$ 是弯曲能量，$K$ 为曲率向量，$L$ 是按完整参数周期计算的弧长。定理允许一般实希尔伯特空间、任意正的参数速度和切向运动。

取普遍常数 $0<\beta<1/4$ 和 $C>0$，令 $H_0=L(0)^\beta E(0)$。解在 $[0,S]$ 光滑且 $S>0$ 就足以得到

$$
\max_{0\le t\le S}L(t)\le 2L(0)+C H_0 S^{1/2-\beta/4},\qquad
 E(S)\le C H_0^{3/(3-\beta)} S^{-\beta/(6-2\beta)} .
$$

直径结论有更直接的形式。给定半径 $R$，从某个时刻起，无论怎样选取中心，曲线上总有点落在这个球外。取当时曲线上的一个点为中心，就得到直径发散。圆心不动的膨胀圆也有这个性质，所以质心发散与整条迁移需要另行证明。

## 核心思路

耗散只能直接控制应力的变化。一段弧上的平均切向、弯曲能和弯矩却能恢复应力的常量部分。把弯矩乘上由这个恢复向量及其导数构成的量，加入局部能量，最难控制的一阶项恰好被抵消。空间和时间导数的两个最大分量方向相同，在反对称配对下也恰好消失。

修正之后的密度可能取负值。只在大小两个区间给出不同判定的地方估计损失，再对小区间平均。于是所有半径上的估计归结为一个连续函数的最大值问题。详细步骤在英文稿第 5、6、8、9 节。

| 要核对的内容 | Lean 文件 |
| --- | --- |
| 任意初始参数、速度方程、转为弧长坐标 | [Solution](../../LengthGrowth/Scale/Solution.lean) |
| 修正项及两次反对称抵消 | [Forms](../../LengthGrowth/Scale/Forms.lean) · [Alternating](../../LengthGrowth/Scale/Alternating.lean) |
| 变动周期和跨尺度估计 | [Budget](../../LengthGrowth/Scale/Budget.lean) · [Radii](../../LengthGrowth/Scale/Radii.lean) |
| 曲率峰值与两个普遍上界 | [Peak](../../LengthGrowth/Scale/Peak.lean) · [Power](../../LengthGrowth/Scale/Power.lean) |
| 原参数下的极限及膨胀圆实例 | [Intrinsic](../../LengthGrowth/Scale/Intrinsic.lean) · [Circle](../../LengthGrowth/Scale/Circle.lean) |

## 证明范围

[原论文第 1.2 节](https://arxiv.org/pdf/2404.12619v3#page=4)询问是否有超出 $O(t^{1/4})$ 的解。[另一个构造](https://github.com/qumiha151-wq/lemniscate-stability-lean/blob/research/remaining-open-problems/OpenProblems/LengthGrowth/LengthGrowth/ActualFlow/SmoothOutcome.lean)给出 $L(t)\sim c\,t^{1/4}\log t$ 且 $c>0$。本目录独立证明所有解都满足的上界，没有调用那个构造的初始剖面证书，也没有确定最优上界。对一般初始曲线，这里以所考察时间段已有光滑解为前提。

在长度项目根目录中运行

```sh
python Research/Scale/verify_sources.py
lake build LengthGrowth.Scale.AxiomAudit
```

第一行核对源码、依赖图和配置，第二行核验数学证明。已用固定依赖在空的项目编译目录中用 Lean 4.33.1 直接重编译 39 个模块，全部通过，无警告。[公理审计](../../LengthGrowth/Scale/AxiomAudit.lean)覆盖该命名空间的 1,362 项声明，另有 43 份逐项报告。只用到 `propext`、`Classical.choice`、`Quot.sound`。中英文文稿均为研究稿。
