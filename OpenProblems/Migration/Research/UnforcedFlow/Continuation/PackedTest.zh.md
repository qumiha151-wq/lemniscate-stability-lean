# 直接计算四项整数检验

[Fast.sound](../../../Migration/PackedTestFinal.lean) 将一次布尔检验的成功输出转换为四个统一误差定理所需的假设。[Fast.complete](../../../Migration/PackedTestFinal.lean) 说明数据结构检验通过时，这一改写也保留原来能够通过的输入。

对一个整数多项式只需同时记录次数上界、系数上界和在 $2^w$ 处的值。对于复系数，分别记录实部和虚部。所有加、减、乘和移位运算都可以逐步计算这三个量。这样可以省去代入前构造整个多项式表达式的步骤。

[空间部分](../../../Migration/PackedTestPair.lean) 同时处理正频率与共轭负频率。[时间部分](../../../Migration/PackedTestTime.lean) 直接处理切比雪夫项及其导数。[四个等式](../../../Migration/PackedTestProducts.lean) 表明，用这种算法得到的输出与先构造表达式再求值完全一样。[数据结构检查](../../../Migration/PackedTestFits.lean) 还限制了空间与时间次数，要求内部位移均为偶数，并逐行检查原函数的常数项为零。

这是计算方法的正确性证明，和具体输入通过核验是两件事。后者还要验证每一段及其接缝。
