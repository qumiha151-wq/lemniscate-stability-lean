# 相似运动的相位密度为什么固定

[目录](../LongChords/README.zh.md) · [原稿第 1 至 2 节](../LongChords/PhaseEllipses.md) · [接触点引理](../../LengthGrowth/LongChords/PhaseContact.lean) · [密度定理](../../LengthGrowth/LongChords/PhaseDensity.lean)

设 $h,g$ 是轮廓在法向、切向的分量，$\kappa$ 处处非零。写 $F=\nu^2$，其中 $\nu=da/ds>0$ 是相位密度。一个时刻的速度系数 $A,B$ 与函数 $F,C$ 满足
$$
  \kappa F+Ah+Bg=0,\qquad C=F_s/2+Ag-Bh .
$$
由相位演化得到 $\kappa(F_s C+2FC_s)$ 是 $h,g$ 的常系数线性组合。这是 `Similarity.Slice.Admissible` 的含义。`Similarity.Slice.fixed_density` 证明，在连通时间区间上，上述恒等式与固定的 $\int\nu\,ds$ 迫使 $\nu$ 不变。

## 用周期极值代替实解析延拓

1. 在 $s=0$ 处把每个时刻的 $F$ 规范到 $1$。速度对 $(A,B)$ 落在一条仿射直线上。连续性保证任意两个速度对的中点仍会出现。上述条件是二次齐次的，由两端和中点的三个值，可将条件延伸到任意线性组合。
2. 取两个时刻的 $F_1,F_2$，令 $m=\min F_1/F_2$。相应的组合 $F=F_1-mF_2$ 非负且有零点。若组合的两个速度系数同时为零，由法向方程即得 $F=0$。否则在接触点 $F=F_s=0$，而 $(h,g)$ 处处不为零，两组系数因此成比例，得到 $F_s C+2FC_s=kF$，其中 $k$ 为常数。
3. 令 $J=FC^2$，则 $J_s=kFC$。若 $k=0$，$J$ 为常数且取到零。若 $k\ne0$，在周期最大值处必有 $FC=0$。两种情形都给出 $J\equiv0$。接触点处 $C\ne0$，故 $F$ 的零点集也是开集。连通性给出 $F\equiv0$。
4. 任意两个时刻的密度成比例，正性和相位总量相等把比例固定为 $1$。

本组从空间方程和上述二次条件出发。[逆相位坐标的推导](../HarmonicMotion/README.zh.md)已核验相位演化方程与这组输入的衔接。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.PhaseDensityAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 169 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/PhaseDensityAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 88 个声明，其中 51 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
