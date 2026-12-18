# 自相似解的前两个能级

[英文证明](Minimum.tex) · [中文导读源文件](Guide.zh.tex) · [Lean 主定理](../../SolitonClassification/Minimum/Theorem.lean) · [复查数据](verification.json)

对自由弹性流的闭合自相似解，令 $U=L\int k^2\,ds$。截至 $36\pi$，可能值恰好只有 $4\pi^2$ 和 $36\pi$。不预设转数、曲率符号、对称性或运动中心。初始方程允许旋转。

| 结论 | 对应的 Lean 定理 |
| --- | --- |
| 所有解在该范围内的取值集合 | [levels](../../SolitonClassification/Minimum/Theorem.lean) |
| 一重圆和一次遍历的伯努利双扭线分别对应两个能级 | [first_two_levels](../../SolitonClassification/Minimum/Theorem.lean) |
| 曲率不恒定的解中，最小值恰为 $36\pi$ | [sharp](../../SolitonClassification/Minimum/Theorem.lean) |
| 第二个能级的全部等号条件 | [minimum_iff](../../SolitonClassification/Minimum/Theorem.lean) |
| 双扭线的实际构造与自相似方程 | [lemniscate_law](../../SolitonClassification/Minimum/Witness.lean) |

这份证明在[零转数结论](../../SolitonClassification/Turning/Theorem.lean)的基础上处理正负一周转数和取等问题。一般闭曲线中，若转数为 $\pm1$ 且 $U\le 4\pi^2+74$，则[非正耗散条件](../../SolitonClassification/Minimum/Physical.lean)已能推出曲率恒定。关键在于闭合使第一谐波受二次量控制，测试函数 $4-k$ 则恰好消去三次矩。双扭线的计算只需[一条矩递推](../../SolitonClassification/Minimum/Wallis.lean)和[两个初等积分](../../SolitonClassification/Minimum/Moments.lean)。

[原文第 1.2 节](https://arxiv.org/html/2404.12619v3#S1.SS2)要求分类所有自相似解。这里给出了低能量范围内的完整分类。更高能量下的解族仍需单独研究。

[复查方法](README.md)使用 Lean 4.33.1。12 个新模块均无警告。165 个依赖模块中的 3,897 个安全条目通过内核重放，未引入项目自定义公理。一个旧依赖的编译器辅助项不参加重放，一个重名定理的证明已另取名字重新验证。
