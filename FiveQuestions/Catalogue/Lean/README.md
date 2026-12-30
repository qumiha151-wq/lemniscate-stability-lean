# 周期轨道与两个矩

[八条 Lean 定理](Disks.lean) · [公理记录](verification.json) · [不变圆盘](../Disks.zh.md) · [形状](../Envelope.zh.md) · [最佳系数](../EnergyWindow.zh.md)

- `forward`、`no_crossing`、`height_step`、`frozen` 验证周期轨道不能穿过只允许单向通过的图，以及由一组这样的图推出的振幅上界。周期为任意自然数。
- `gram` 验证两个平面向量的恒等式，用于建立圆盘坐标。
- `moment_ratio` 验证两组幂级数系数的比值递推。`covariance` 与 `mixtures` 处理任意有限组权重的同序不等式与切线估计。

使用 Lean 4.33.1 和固定 mathlib 缓存直接编译，无警告，公理仅为标准项。解析圆盘的存在性、平均方程、无穷级数与实际曲线的结论仍由书面证明承担。
