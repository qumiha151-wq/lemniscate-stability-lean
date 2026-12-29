# 平面闭曲线的自由弹性流

[四页中文总览](OpenProblems/Results.zh.pdf) · [六个问题与 Lean 主定理](OpenProblems/README.md) · [论文目录](OpenProblems/Topics.zh.md) · [最终清单](OpenProblems/Completion.zh.md) · [全库核验](OpenProblems/Audit/README.zh.md)

本分支整理 Miura 与 Wheeler [论文第 1.2 节](https://arxiv.org/html/2404.12619v3#S1.SS2)中的六个问题。每个问题有独立的证明入口。稳定性原工程保留在仓库根目录，相关专题分别放在 `OpenProblems` 的子工程中。

| 问题 | 证明入口 |
| --- | --- |
| 伯努利双扭线的稳定性 | [原稿对应](Lemniscate.lean) · [稳定性定理](Lemniscate/LemniscateStability.lean) · [谱隙](OpenProblems/LemniscateSpectrum/) |
| 闭合自相似解 | [解析分类、能级与旋转](OpenProblems/SolitonClassification/) |
| 长度增长 | [任意转数的对数增长例子](OpenProblems/LengthGrowth/Research/AllTurnLimits/README.zh.md) |
| 弧长质心逃逸 | [转数一的解析构造](OpenProblems/CentroidEscape/Research/Radial/) |
| 自由流迁移 | [嵌入初值与指定长度](OpenProblems/Migration/Research/EmbeddedMigration/) |
| 正长度惩罚流迁移 | [有界系数区间上的共同初值](OpenProblems/PenalizedMigration/Research/EmbeddedPenalty/) |

使用 Lean 4.33.1。根目录的 `lake +leanprover/lean4:v4.33.1 build` 只编译双扭线工程。其余工程从各自的 `lakefile.lean` 所在目录构建。子工程之间存在相对路径依赖，请保留目录结构。

[核验范围](OpenProblems/Verification.zh.md) · [文稿遗漏核查](OpenProblems/Audit/Scope.zh.md) · [总览 LaTeX 源码](OpenProblems/Results.zh.tex)
