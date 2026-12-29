# 循环配对的形式化范围

[正文](../README.zh.md) · [有限核验](../Verification.zh.md) · [编译记录](verification.json)

- [AngleCorrection.lean](AngleCorrection.lean) 包括横向校正导数、相位均值的代数化简、两侧同一校正的消去、方向方程的误差、相位提升读数。
- [CyclicClosure.lean](CyclicClosure.lean) 在任意有限交替循环上工作。由相邻两个参考冲量之差、两类边界余量和交替角度的零和，推出全部联立方程的面符号。最后从长方体的 Poincaré–Miranda 定理得到一个公共解，并恢复六组原始匹配条件和全局角度条件。对照正文 (9)，角度行乘了正数 $n$。

使用 Lean 4.33.1 和原仓库的 SolitonClassification 依赖。在完整仓库的本目录内运行 `lake build`。本次记录来自直接编译两个模块，复用固定版本的依赖缓存，逐项检查 13 条声明。全部只依赖标准公理。

**输入条件**　Estimates 中的单段解析估计、区间程序给出的边界界限、截面映射的连续性仍作为输入。由真实曲线导出这些输入、拼接光滑性、从几何图形取回整数和最终计数的完整证明见正文。
