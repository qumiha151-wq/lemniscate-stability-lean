# 从两段转向判定伯努利双扭线

[中文导读](Guide.zh.tex) · [英文证明与常数推导](Paired.tex) · [曲线定理](../../SolitonClassification/Paired/Theorem.lean) · [核验记录](verification.json)

平面闭曲线满足自由弹性流的自相似方程，允许旋转、平移和伸缩。设总转角为零，$L\int_0^L k^2\,ds\le36\pi$。如果一周可以分成曲率非负和非正的两个区间，就必为单覆盖伯努利双扭线。两个区间自动等长，内部的曲率符号严格，转角分别为 $3\pi/2$ 和 $-3\pi/2$。旋转系数为零，两个分点都在伸缩中心。

无需预先知道中心在哪里、拟合形状或假设镜像对称。把第二段倒过来，使用共同的切线角。端点匹配使两段的边界项成对抵消。向误差行列式加一个位置投影，使旋转系数以正平方的形式出现。再用同一个角度积分比较两段上的弧长权重，排除任何偏离双扭线转角的情形。

| 证明环节 | Lean 文件 |
| --- | --- |
| 从弱曲率符号得到转角范围 | [Supports](../../SolitonClassification/Paired/Supports.lean) · [Band](../../SolitonClassification/Paired/Band.lean) |
| 旋转系数的二次估计 | [Rotation](../../SolitonClassification/Paired/Rotation.lean) · [Gauge](../../SolitonClassification/Paired/Gauge.lean) |
| 两轮误差估计 | [Projection](../../SolitonClassification/Paired/Projection.lean) · [Refinement](../../SolitonClassification/Paired/Refinement.lean) |
| 端点不等式与旋转消失 | [Weights](../../SolitonClassification/Paired/Weights.lean) · [Rigidity](../../SolitonClassification/Paired/Rigidity.lean) |
| 原曲线的中心、周期和精确参数式 | [Centers](../../SolitonClassification/Paired/Centers.lean) · [Theorem](../../SolitonClassification/Paired/Theorem.lean) |

这个定理把低弯曲能、零总转角的其余可能性限制到反复改变转向的曲线。它没有枚举任意能量的自相似解。

本次核验共 128 个项目模块。新增 20 个模块均无警告。公理检查覆盖 2421 个声明，其中 581 个属于本节命名空间。独立内核重放通过 3029 个安全条目，没有项目公理。跳过旧依赖中的一个编译器辅助条目，对重名定理的另一份证明换名复核。[复算步骤](README.md)
