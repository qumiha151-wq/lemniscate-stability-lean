# 相位方程的相似运动恰为膨胀椭圆

[目录](../LongChords/README.zh.md) · [原稿](../LongChords/PhaseEllipses.md) · [密度固定](../PhaseDensity/README.zh.md) · [谐振子方程](../HarmonicMotion/README.zh.md)

本页所有定理位于 `LengthGrowth.LongChords.Similarity`。分类针对下式中的光滑闭浸入解，中心固定且已移到原点。
$$
 X_t=-\frac{3\gamma}{|X_a|^2}\left(\frac{X_a}{|X_a|^2}\right)_a,\qquad \gamma>0 .
$$

## 必要性

[PhaseSimilarity](../../LengthGrowth/LongChords/PhaseSimilarity.lean) 定义 `Effective` 和 `Motion`。弧长轮廓 $Y(s)$ 与解的关系为
$$
 X(t,q(t,s))=\lambda(t)e^{i\theta(t)}Y(s),\qquad q_s>0.
$$
标签提升 $q$ 允许随时间改变，每绕轮廓一个周期增加固定的相位。光滑性只要求到计算中实际需要的阶数。

[PhaseNecessity](../../LengthGrowth/LongChords/PhaseNecessity.lean) 的 `Motion.components` 对上式求导，保留 $q_t X_a$，再用原方程消去 $X_t$。投影得到逆坐标的两个方程。`Motion.ellipse` 给出正频率 $\omega$、全局递增换元和线性无关的两个系数向量。在新参数下，轮廓是它们与 $\cos(\omega\sigma),\sin(\omega\sigma)$ 的线性组合。尺度满足
$$
 \lambda(t)^4=\lambda(t_0)^4+12\gamma\omega^2(t-t_0).
$$
对非圆椭圆，转角和所有相位标签均不随时间变化。这里允许任意多重覆盖。

## 充分性

[EllipseTime](../../LengthGrowth/LongChords/EllipseTime.lean) 从任意线性无关的 $v,w\in\mathbb C$ 出发，取 $Z(u)=v\cos u+w\sin u$。相位满足 $da/du=\omega|Z_u|^2$。每圈恰好增加 $\omega\pi(|v|^2+|w|^2)$。

[EllipseConverse](../../LengthGrowth/LongChords/EllipseConverse.lean) 的 `Axes.converse` 对任意给定的总相位周期 $P>0$ 和覆盖次数 $n\ge1$ 选取匹配的 $\omega$，给出逆参数和伸缩因子，并验证光滑性、正则性、周期、整圈增量和 `Effective` 方程。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.EllipseConverseAudit`。本组 5 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 176 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/EllipseConverseAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 443 个声明，其中 291 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
