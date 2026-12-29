# 有向切线和直线交点

[Contact.lean](Contact.lean) 的七条定理分为三组。

- moment 与 correction 验证[有向切线](../README.zh.md)第 2 节的两项消去。
- level 与 budget 验证[交点对](../Pairs.zh.md)中的单层计数，以及把速度平方计入接触数值的代数步骤。
- energy 与 remainder 验证两个能量恒等式的被积式。control 从微分不等式和有界时间区间上给定的接触量上界推出式 (6)。只对连续能量作右微分，不要求误差函数光滑。

使用 Lean 4.33.1 和固定版本的 mathlib，构建命令为 `lake build`。[编译记录](verification.json)来自直接编译和逐条公理打印，复用本地缓存。七条定理都只依赖标准公理。

时空面积公式、从几何演化导出积分恒等式、以直线交点表控制累积误差的完整论证见正文。这些步骤没有包含在 Lean 证明中。
