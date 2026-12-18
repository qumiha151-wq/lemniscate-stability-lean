# 任意有界长度范围内的有限分类

[英文证明](Preparation.tex) · [中文导读源码](Guide.zh.tex) · [Lean 总定理](../../SolitonClassification/Preparation/Theorem.lean) · [复核记录](verification.json)

[Miura–Wheeler 第 1.2 节](https://arxiv.org/html/2404.12619v3#S1.SS2) 提出了闭合自相似解的分类问题。在已有[全局解析参数表](../../SolitonClassification/Families/Theorem.lean)的基础上，这里证明了任意归一化长度上界内的有限分块定理。允许旋转、自交、任意转数和重复绕行。

| 分类方式 | 长度如何计算 |
| --- | --- |
| 保留方向和遍历次数 | 给定遍历的总长度 |
| 有方向的原始解 | 最短正周期 |
| 不计方向和遍历次数的图像 | 规范代表的最短正周期 |

三种表各自由有限个互不重叠的参数块组成。每块有零至四个可在开单位区间内独立取值的实参数，且参数可从归一化数据局部解析地读回。因此，在每个有界长度范围内，孤立的规范数据只有有限多个。如果其中有无穷多类，就含有一条无重复的解析弧。

**尚未解决的部分**包括逐一计算高能区域的解族、确定非空参数块的数目和维数，以及判定正维族是否实际出现。

## 证明路线

1. [实解析预备定理](../../SolitonClassification/Preparation/Weierstrass.lean)把局部解析零点转成首一多项式。附加条件只需在这些根上作[精确多项式代换](../../SolitonClassification/Preparation/Restriction.lean)。
2. [次数归纳](../../SolitonClassification/Preparation/Branches.lean)延拓公共根，[罗尔定理](../../SolitonClassification/Preparation/Isolation.lean)排除重根分裂。把端点标记为根后，可作[有限分层](../../SolitonClassification/Preparation/Cylinder.lean)。
3. [紧区间量词](../../SolitonClassification/Preparation/Projection.lean)处理周期内所有临界点。[有界分块](../../SolitonClassification/Preparation/Adapted.lean)处理重叠与边界。[极限论证](../../SolitonClassification/Preparation/Limits.lean)保证非圆闭合解与圆解分离。

[复算命令](README.md)使用 Lean 4.33.1。共核对 384 个模块，41 个新模块没有警告。内核重放通过 5,491 个安全条目，无项目自定义公理。另有 12 个重名证明换名复核，4 个编译器生成的递归辅助项未参加重放。
