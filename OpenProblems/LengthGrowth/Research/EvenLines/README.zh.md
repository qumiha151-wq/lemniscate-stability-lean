# 中心奇偶分量和两个平坦端的共同权重

[`common_solvers`](../../LengthGrowth/TwoEnds/CommonWeight.lean) 解决[一般转数构造第 2 节](../RotatingFront/AllTurning.md)选取时间权重的问题。给定任意 $\varepsilon>0$，可以取同一个 $0<\eta<\min(\varepsilon,1/8)$，使下面三种半轴问题都有有界线性解算子。

| 空间部分 | 零点处的边界条件 | 算子 |
| --- | --- | --- |
| 中心奇分量 | $u=u''=0$ | $A_0-w\partial_x+J$ |
| 中心偶分量 | $u'=u'''=0$ | $A_0-w\partial_x+K$ |
| 两个平坦端各自使用 | $u'=u'''=0$ | $A_0=-\partial_x^4-\frac52\partial_x^2-2$ |

假设 $|w|\le 1/8$，两种中心算子保持实值，$J,K$ 分别在相应的四阶定义域上紧，并受前三级范数 $\|u\|_2+\|u'\|_2+\|u''\|_2$ 控制。这里下标 2 表示 $L^2$。[具体剖面的中心取值修正](../CenteredVariation/README.zh.md)已验证。

[`Solves`](../../LengthGrowth/ActualFlow/EdgeResponse.lean) 给出加权未知量 $p$ 及 $q=g+Ap$。把正时间的实值输入 $g$ 在负时间延拓为零后，$p_\tau=q+\eta p$ 在整条时间轴上以弱导数意义成立。初值自由。移动区间上的拼接与非线性演化仍是后续步骤。

## 证明

1. [偶分量能量估计](../../LengthGrowth/TwoEnds/EvenEstimate.lean)直接分部积分。边界条件消去边界项，得到 $\|u'\|_2^2\le\|u\|_2\|u''\|_2$，以及半平面 $\Re z\ge-1/4$ 上的导数逆估计 $61/10$。乘以漂移系数后严格小于 1。
2. [加入漂移](../../LengthGrowth/TwoEnds/EvenDrift.lean)后，[高频估计](../../LengthGrowth/TwoEnds/EvenExterior.lean)吸收低阶项。对一般紧扰动，用有限秩近似留下范数至多 $1/600$ 的余项。
3. [有限维消元](../../LengthGrowth/TwoEnds/FiniteReduction.lean)把剩余的可逆性等价地写成[解析行列式](../../LengthGrowth/TwoEnds/EvenDeterminant.lean)非零。高频估计排除恒等于零的情形，故 $\Re z\ge-1/8$ 中[只有有限个例外点](../../LengthGrowth/TwoEnds/EvenSpectrum.lean)。
4. [同一竖线](../../LengthGrowth/TwoEnds/EvenLine.lean)避开奇、偶两组例外点，用连续性控制线上有界的一段，再接上高频估计和时间傅里叶乘子。

## 复核

在 [LengthGrowth](../../) 运行 `lake build LengthGrowth.TwoEnds.EvenLinesAudit`。本组 10 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 319 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/TwoEnds/EvenLinesAudit.lean)覆盖本次导入的 `LengthGrowth.TwoEnds` 中 42 个声明，其中 36 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
