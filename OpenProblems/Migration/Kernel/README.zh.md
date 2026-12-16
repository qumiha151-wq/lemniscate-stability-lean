# 用 Lean 内核独立核验迁移轨道的最后一段

[局部方程](KSectionFull453.lean) · [端点和预算](KSectionEdge453.lean) · [公理清单](verification.json) · [完整迁移证明的验证范围](../Native/README.zh.md)

## 这次核验说明了什么

在物理时间靠近终点，曲线的角度由一张分段多项式表描述。取表中的 `P453`，保留原来的两端、角度、半径和高度数据。原证明在这段用了两次 `native_decide`。这里重新证明同样的两个命题，四个受检查的声明只依赖标准公理。输入文件共 321,160 字节，复核这一段无须下载全轨道压缩包。

| 结论 | 含义 |
|---|---|
| `P453.accepted` | 代入整数系数后，四组误差检验都为真 |
| `P453.actual` | 候选段满足规定的残差上界 |
| `P453.edge_checks` | 时间宽度、端点匹配和本段预算的检验都为真 |
| `P453.localFlow` | 得到原来的局部命题 `Assembly.Edge 0 E454 E453` |

装配顺序和物理时间相反。编号 0 的首个边界是物理终点，见 [Edge 的定义](../Migration/AssemblyEdge.lean)。本文件夹独立编译，和完整验证共用命名空间。**它只覆盖一段**。完整轨道仍有 454 段，已发布的整条迁移定理仍保留 908 项原生判定依赖。不能由本段单独推出越线。

## 怎样减少内核运算的峰值内存

直接化简一整段的判定式会反复计算很大的有符号整数。证明先取出九个中间结果。每个结果都由次数、系数上界和编码整数构成。`verify_pair%` 在元程序中调用 `unsafe Meta.evalExpr` 产生一个候选常量，然后为“原式等于这个常量”提交反身性证明。Lean 内核必须独立判定原式与常量定义相等。候选值算错会导致检查失败。证明用这九个等式改写，最后以可归约的判定项完成计算。端点检验直接用 `decide +kernel`。

二进制读入和候选值产生都属程序步骤。它们不提供数学公理。复核脚本还会在编译前对照[全轨道清单](../Native/verification.json)检查六个输入和两个端点的 SHA-256，逐段比较原文件中的候选数据、两端定义和侧条件。这些比较让读者可以确认检查的是哪一段。数学结论由生成的 Lean 项给出。

## 怎样复核

使用仓库锁定的 Lean 4.33.1、Mathlib 与 Python 3.11 或更高版本。从 `OpenProblems/Migration` 执行

```sh
lake build Migration.AssemblyEdge Migration.FastRateFinal Migration.BandTestFinal
lake env python Kernel/recheck.py
```

脚本仅使用 Python 标准库。它在 `Kernel/.build` 内把输入恢复为整数表，依次重新编译 `Wire`、`Gates` 和两个证明文件，严格检查上述四个结论的公理清单。运行记录写到 `Kernel/.build/run.json`。提供的[核验记录](verification.json)来自单线程运行，项目和 Mathlib 的导入模块已预编译。四个文件合计约九分钟，具体时间随机器变化。
