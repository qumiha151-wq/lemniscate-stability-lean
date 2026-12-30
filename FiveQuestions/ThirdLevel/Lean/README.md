# 第三能级的傅里叶估计

[证明正文](../Fourier.zh.md) · [Lean 源码](FourierDual.lean) · [公理输出](verification.json)

这里直接用 Lean 4.33.1 和固定的 mathlib 缓存编译了七个定理，公理输出只含标准公理。在装好相应依赖的环境中也可于本目录运行 `lake build`。

- `perspective` 和 `endpoints` 证明，固定曲率形状后，正文 (8) 的界只需在两个能量端点验证。两个权重可以为零。
- `eliminate_tail`、`tail_fourth` 分别用于消去高频导数的二次式和控制四次项。
- `low_modes` 核对 (6) 中两个频率混合项的抵消和配方后的一次项。源码中的变量 b 代表第二个复系数平方的实部，y 代表第二个复系数的平方与第三个复系数共轭相乘后的实部。
- `dissipation_identity` 和 `dual_gap` 给出 (1) 的代数变换和从检验函数的严格余量到 $1/500$ 的推论。

该模块不包含周期函数的傅里叶分析、几何闭合估计或[有理数程序](../fourier.py)的正确性证明。
