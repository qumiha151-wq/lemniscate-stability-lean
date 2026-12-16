# 分开计算三个频带

在角度多项式中，端点已经单列。第 $j$ 个余项的时间因子具有形式

$$
  2\cos((j+2)t)-2\cos(\epsilon_j t),\qquad
  \epsilon_j\in\{0,1\},\quad \epsilon_j\equiv j\pmod2 .
$$

将它乘以空间多项式后，沿时间方向的频率只落在三个位置附近。正频率 $j+2$，负频率 $-j-2$，以及中心的 $0,\pm1$。直接为每项留出整个时间频带，绝大部分位置都是零。

[分解](../../../Migration/FastTimePieces.lean)保留三份独立的位置和一份系数上界。[归并](../../../Migration/FastTimeTree.lean)每次合并相邻的两段，只在最后一次组装时才同时写入三组数据。这一改变只用整数的加法、乘法分配律和二进制移位性质。[等价定理](../../../Migration/FastTimeFinal.lean)对所有输入成立，直接复用原有的解析误差界。
