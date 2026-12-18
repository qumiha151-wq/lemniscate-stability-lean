# 零总转角闭曲线的两个拐点与双扭线刚性

[中文导读](Guide.zh.tex) · [英文证明](Turning.tex) · [分类定理](../../SolitonClassification/Turning/Theorem.lean) · [核验记录](verification.json)

净转角为零、$U=L\int_0^L k^2\,ds\le36\pi$ 的平面闭曲线，如果在自由弹性流下作自相似运动，就一定是走一遍的伯努利双扭线。起初允许平移、旋转和伸缩。最终旋转系数为零，两个拐点位于伸缩中心，沿曲线相距半周。此前的[两段转向定理](../../SolitonClassification/Paired/Theorem.lean)所需要的曲率符号条件已经由闭合、能量和方程推出。

更一般地，令 $F=k_{ss}+k^3/2$。对同样满足净转角和能量限制的任意光滑闭浸入，只要

$$
 L^4\left(2L\int F^2\,ds-\int k^2\,ds\int kF\,ds\right)\le390,
$$

曲率每周就恰有两个零点，过零时 $(L/(2\pi))^2|k_s|>0.01$。因此在长度和弯曲能演化恒等式成立的时刻，若有额外零点，则 $U'<-390/L^4$。常数没有追求最优。

| 推导环节 | Lean 文件 |
| --- | --- |
| 闭合条件和误差估计 | [Locking](../../SolitonClassification/Turning/Locking.lean) · [Tracking](../../SolitonClassification/Turning/Tracking.lean) |
| 从平方积分到逐点控制 | [Window](../../SolitonClassification/Turning/Window.lean) · [Kernels](../../SolitonClassification/Turning/Kernels.lean) |
| 零点方向和数目 | [Transverse](../../SolitonClassification/Turning/Transverse.lean) · [Crossings](../../SolitonClassification/Turning/Crossings.lean) |
| 实际弧长参数和耗散间隙 | [Flow](../../SolitonClassification/Turning/Flow.lean) |
| 自相似解的精确结论 | [Balance](../../SolitonClassification/Turning/Balance.lean) · [Theorem](../../SolitonClassification/Turning/Theorem.lean) |

本次核验涵盖 154 个项目模块，新增 27 个模块均无警告。公理检查覆盖 3073 个声明，其中 652 个属于本节命名空间。独立内核重放核对了 3690 个安全条目，没有项目自设公理。跳过一个旧依赖中的编译器辅助条目，对一份重名证明换名复核。[复算步骤](README.md)

本节不对超过上述能量上限的所有自相似解作出分类。
