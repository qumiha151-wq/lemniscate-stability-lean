# 从逆相位坐标到非退化椭圆

[目录](../LongChords/README.zh.md) · [原稿](../LongChords/PhaseEllipses.md) · [密度定理](../PhaseDensity/README.zh.md) · [从谐振子方程出发的已有定理](../../LengthGrowth/ActualFlow/PhaseEllipse.lean)

对弧长轮廓 $Y$，设 $q(t,s)$ 是对应于弧长 $s$ 的相位标签，$\nu=q_s>0$。记 $d=3\gamma/\lambda^4$，$A=\lambda^3\lambda'/(3\gamma)$，$B=\lambda^4\theta'/(3\gamma)$。`Similarity.Evolution` 以逆坐标形式写下两个分量方程
$$
 \kappa\nu^2+Ah+Bg=0,\qquad
 q_t=d\nu(\nu\nu_s+Ag-Bh).
$$
允许 $A,B$ 随时间变化。每个周期相位增加同一个常数，初始时无须指定相位分布。

1. [曲率和混合偏导](../../LengthGrowth/LongChords/PhaseShape.lean)。$D=Ah+Bg$ 满足 $D_s=B+(Ag-Bh)D/\nu^2$。若有零点，则乘积分因子后在相隔一个周期的两点都为零。罗尔定理给出 $B=0$，进而 $D\equiv0$。这与闭合正则曲线不可能处处平直矛盾。
2. [相位分布](../../LengthGrowth/LongChords/PhaseEvolution.lean)。从 $q$ 的二阶光滑性推出混合偏导可交换。令 $F=\nu^2$，$C=q_t/(d\nu)$。对第一个分量方程求时间导数，得到 $\kappa(F_s C+2FC_s)=-(A'h+B'g)/d$。`Evolution.freeze` 随即给出 $\nu$ 不随时间变化，`Evolution.seam` 说明标签至多整体平移。
3. [分类](../../LengthGrowth/LongChords/HarmonicMotion.lean)。以 $d\sigma/ds=1/\nu$ 作全局换元，令 $\Pi=\nu T$。构造 `RelativeProfile` 所需的所有数据和周期性证明，再由 `Evolution.harmonics` 得到正频率和两个线性无关的系数向量。`Evolution.same_dilation` 给出 $A$ 固定，`Evolution.expands` 给出 $A>0$，`Evolution.noncircle` 排除非圆轮廓的旋转与相位漂移。

结论适用于相位极限的方程。原平面自由弹性流的相似解在[独立的分类项目](../../../SolitonClassification/README.md)中处理。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.HarmonicMotionAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 172 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/HarmonicMotionAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 264 个声明，其中 166 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
