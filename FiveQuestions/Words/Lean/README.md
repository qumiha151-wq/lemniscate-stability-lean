# 任意多段同时配对

本目录对应[符号构造](../README.zh.md)第 4 节和第 6.1 节。使用 Lean 4.33.1，导入原工程中的闭长方体 Poincaré–Miranda 定理。

| 结果 | 已核对的内容 |
|---|---|
| [Gluing.lean](Gluing.lean) 中的 simultaneous | 以一个任意自然数表示内点个数。由连续性、相邻行的误差和边界数据，证明所有实际配对残差同时为零 |
| 同文件的 balance_model、balance_error、balanced | 消去相邻偏移和能量变量，控制合并误差。每三个正增量和两个负增量的总和为零 |
| [Primitives.lean](Primitives.lean) | 代入振子微分式后，核对横向和纵向第二原函数的导数代数式 |

在完整仓库的本目录中，可用下列命令构建。

~~~sh
lake build
~~~

[本次编译记录](verification.json)使用固定版本的 Lean 编译器和原工程已有的依赖对象，两个文件分别编译，检查七条公理输出。它没有重新构建原工程或用独立内核重放依赖。公理检查仅出现以下标准公理。

~~~text
propext
Classical.choice
Quot.sound
~~~

**尚未形式化的输入。** Witness 中的边界条件、振荡平均误差和配对映射连续性由正文提供。区间程序、无穷尾界的全部不等式、由零点恢复光滑闭曲线、读回字串和熵计数都在这两份 Lean 文件的证明范围之外。
