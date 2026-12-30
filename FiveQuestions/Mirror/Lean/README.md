# 反射边处的离散变分证明

[书面证明](../Crossing.zh.md) · [Lean 源码](ReflectedEdge.lean) · [内核输出摘要](verification.json)

这里核验标准映射第一次到达反射边时的两个关键不等式。使用整数索引，无须用有限长轨道代替负无穷端。

设 $X_i$ 是标准映射的顶点坐标，$Z_i$ 为相应的变分，$\Delta X_i=X_{i+1}-X_i$。输入 HalfOrbit 包括
$$
 \Delta X_i-\Delta X_{i-1}=a\sin X_i,\qquad
 \Delta Z_i-\Delta Z_{i-1}=a\cos X_i\,Z_i .
$$
第一式用到 $i=1$，第二式用到 $i=0$。还要求 $a>0$，$0<X_i<\pi,\ \Delta X_i>0$ 对 $i\le0$ 成立，$X_0+X_1=2\pi$，$X,Z$ 在负无穷趋零，$Z$ 在负无穷尾部为正。这些条件来自[首个交点的构造](../Crossing.zh.md)。

- tail_increase 和 comparison 证明负无穷端的递增判据及 Wronskian 比较。
- sin_chord 和 edge_chord 从正弦的导数与余弦的严格单调性推出两种弦斜率不等式。
- wr_limit 和 half_positive 验证 Wronskian 极限和 $Z_i>0$ 一直到 $i=1$。
- edge_transverse 给出 $(Z_0+Z_1)/2>0$。edge_slope 在 $a=16$ 时给出 $Z_1-Z_0>0$。

在本目录按工具链和 mathlib 固定版本执行下列命令即可构建。

~~~sh
lake build ReflectedEdge
~~~

本次记录来自直接调用 Lean 4.33.1 编译器及已有依赖缓存，八条声明均检查公理，无警告。实际流到标准映射的极限、同宿交点的解析延拓、任意长拼接和点集计数保留为书面证明。
