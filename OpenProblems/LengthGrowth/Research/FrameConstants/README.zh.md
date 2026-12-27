# 同一材料标签下的两条坐标分量

[原稿第 2 节](../LongChords/MacroscopicPhase.md) · [逆映射的运动](../BendingTransport/README.zh.md) · [常数证明](../../LengthGrowth/LongChords/FrameConstants.lean)

设 $x$ 是周期为 $P$ 的材料参数，$\rho=d\sigma/dx$，$u,p,f$ 分别为归一化曲率、曲率梯度和力。材料参数下的两个 Frenet 方程给出
$$
 \varepsilon u_x=\rho p,\qquad \varepsilon p_x=\rho(\varepsilon f-u^3/2).
$$
[`Sample`](../../LengthGrowth/LongChords/SampleTransport.lean) 用同一个样本定义正则化密度 $b=\rho(u^2/2+\varepsilon^2)$、耗散密度 $h=\rho(f^2-\varepsilon u f)$ 和通量 $F=pf-\varepsilon u f_x/\rho$。

## 空间换元和速度

沿用[弯曲标签](../BendingTransport/README.zh.md)中的 $D,A,m$，在 $y$ 坐标内有 $g=\rho x_y$ 和 $v=\rho(D-A-F)/b$。`Sample.tangential` 证明
$$
 gm q=gpf-\varepsilon u f_y+mv.
$$
[`Component.axis`](../../LengthGrowth/LongChords/CoordinateFrame.lean) 对每条坐标分量构造同一质量、同一切向速度的标架。`Component.velocity` 把标架速度写成材料速度加上移动标签的贡献，`Component.aligned` 检查两分量的正交关系。长度、耗散与输运项零均值都在换元后保持。

## 常数只依赖原有界

若 $0<c\le 1\le A$，归一化长度在 $[c,A]$，应力模至少为 $c$，且质量、$|u|,u^2/2,|p|$ 至多为 $A$，则当 $0<\varepsilon\le 1$ 且 $4\varepsilon A\le c^4$ 时，`Sample.bounds` 给出统一常数
$$
 \max\{A,1/c^2,28A/c^4\}.
$$
这里直接把[局部弯曲质量估计](../../LengthGrowth/LongChords/LocalMass.lean)用于一个周期，得到 $m\ge c^4/(28A)$。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.FrameConstantsAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 235 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/FrameConstantsAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 2153 个声明，其中 1527 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
