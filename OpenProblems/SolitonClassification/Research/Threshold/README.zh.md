# 自相似解必须越过的两个曲率界限

[英文证明](Excursions.tex) · [两页中文导读](Guide.zh.tex) · [独立复算](README.md) · [核验记录](verification.json)

令 $R$ 为曲率均方根，$m$ 为有符号曲率的平均值，$\eta=59/32768$。若闭曲线在自由弹性流下作自相似运动，则它要么是圆的某次覆盖，要么同时满足

$$
\min k<-\frac78\bigl(R+\eta(R-m)\bigr),\qquad
\max k>\frac78\bigl(R+\eta(R+m)\bigr).
$$

因此曲率的振幅 $\max k-\min k$ 严格大于 $7(1+\eta)R/4$。结论允许转动、平移、自交和任意转数。整个证明不需要数值积分。

## 为什么要引入一个自由参数

用 $x$ 表示曲率，$y=2x''+x^3$。若 $x\ge-7r/8$，则一圈上的积分满足

$$
\int (y^2-r^2xy-r^4x^2+r^6)\,ds\ \ge\ \eta r^4 \int(x-r)^2\,ds .
$$

加一个导数就能配出两个平方。自相似解的左边恰好等于 $L(r^2-R^2)(r^4-2a)$，其中 $a>0$ 为膨胀率。先代入 $r=R$，再改用 $r=R+\eta(R-m)$，就能给出严格余量。反转曲率符号得到另一侧。系数选择参考了代数搜索，正式证明只用精确恒等式和不等式。

| 想看的结论 | Lean 文件 |
| --- | --- |
| 平方和与边界取等的处理 | [Integral](../../SolitonClassification/Threshold/Integral.lean) |
| 两个矩、尺度变化与曲率振幅 | [Orbits](../../SolitonClassification/Threshold/Orbits.lean) |
| 实际闭浸入上的圆或大幅变向 | [Curves](../../SolitonClassification/Threshold/Curves.lean) |

核验包含 28 个模块，内核重放了 553 个安全声明。项目命名空间中的公理审计覆盖 535 个声明，其中本组 91 个。没有增加公理。这个判据排除了一部分非圆候选，仍需研究通过判据的所有解如何分族。
