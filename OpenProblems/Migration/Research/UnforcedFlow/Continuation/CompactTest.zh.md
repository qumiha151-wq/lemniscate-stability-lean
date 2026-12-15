# 加速核验时的三个整数恒等式

这部分只改变整数的计算顺序，不改变误差界。[最后的等式](../../../Migration/CompactTestFinal.lean)对任意输入成立。

1. **负频率排列**。一行的负频率要反向存放。先把共同的二进制位移提出来，两个片段相加时只计算位移差，合并后才恢复共同位移。[位移恒等式](../../../Migration/CompactTestShift.lean)
2. **切比雪夫导数**。记 $Y=e^{it}$。$T'_j(\cos t)/j$ 的 Laurent 展开是 $Y^{j-1}+Y^{j-3}+\cdots+Y^{1-j}$。把同一段整数重复 $2r$ 次，可以先重复 $r$ 次，再把所得整数移位并加到自身。所需递归层数只随 $j$ 的对数增长。[倍增法](../../../Migration/CompactTestRepeat.lean)及[时间导数公式](../../../Migration/CompactTestStep.lean)
3. **取出各个系数**。每隔 $w+1$ 位出现一个 $1$ 的掩码也可用倍增法求出。将乘以 $2^w-1$ 写成左移后减去原数。[掩码等式](../../../Migration/CompactTestMask.lean)

[核验定理](../../../Migration/CompactTestFinal.lean)只用普通 Lean 证明。把它应用到具体数据时，可以让原生求值程序计算布尔条件。这种应用需要信任 Lean 的原生求值，因此单独记录，与通用定理的公理检查分开。
