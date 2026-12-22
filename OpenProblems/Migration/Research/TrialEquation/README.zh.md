# 统一零频率的近似逆和一阶误差增益

对输入分量 $j$、频率 $m$，选择带符号的速率参数 $\nu_j=s_j(1+m^2)$，其中 $s_j=\pm1$ 是相应的扩散方向。对任意时间输入用[已有积分算子](../../Migration/Carrier/Evolution/EntrySolution.lean)解标量方程。空间傅里叶展开后得到第 $j$ 列试解 $P_{\cdot j}$。当 $m=0$ 时仍有 $|\nu_j|\ge1$。

[`Law.trial_identity`](../../Migration/Carrier/Macro/TrialEquation.lean) 证明对每个时间 $L^1$ 输入，逐列有

$$
(\partial_t-A)P=I-K.
$$

$A$ 是[前节的空间矩阵](../AdjointControl/README.zh.md)。时间导数按区间积分恒等式理解。$K$ 由另一条绝对收敛的算子级数定义，代回原方程后才证明两者的关系。

## 频率的二次项如何抵消

设 $n$ 是积分核作用后的频率。在二阶项中，两次空间微分带来 $-n^2$，标量方程带来 $1+m^2$。由于

$$
|1+m^2-n^2|\le 2(1+|n-m|)^2(1+|m|),
$$

频差的两次幂可由核的傅里叶系数矩吸收。[误差估计](../../Migration/Carrier/Macro/ShiftedError.lean)随后只需要输入频率的一次幂。

## 每一列的界

[`trial_gain` 和 `damping_bound`](../../Migration/Carrier/Macro/ModelGain.lean) 给出试解的两阶空间增益以及时间方程中阻尼项的有界性。[`remainder_gain` 和 `remainder_trace`](../../Migration/Carrier/Macro/RemainderGain.lean) 给出

$$
\begin{aligned}
 (1+|m|)\|K_{ij}\|_{p\to p}&\le M(m_i-m),\\
 \|K_{ij}\|_{1\to\infty}&\le N(m_i-m)(1+|m|).
\end{aligned}
$$

对每个指定阶数都可选取该阶加权可和的 $M,N$。第一行同时适用于 $L^1$ 和连续路径的一致范数。两行合用时，第一次应用 $K$ 获得的频率权重可供第二次从可积时间数据转到连续路径时使用。

## 接续证明

[从可解右端的稠密性构造有界线性右逆](../KernelApproximation/README.zh.md)给出从有限秩逼近到精确右逆的通用证明。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Macro.TrialEquationAudit`。本组 12 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 343 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Macro/TrialEquationAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Macro` 中 535 个声明，其中 377 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
