# 第 8 节的周期波与拉直判据

[解析稿导读](README.zh.md) · [全仓核验范围](../../../Verification.zh.md)

以下定理从显式平稳波出发。最后一行证明任意给定的全时正则周期自由流，若从指定的小扰动出发，就满足拉直结论。全时流的存在性另需证明。

| 结论 | 证明与 Lean 源码 | 独立编译记录 |
| --- | --- | --- |
| 平稳弹性波 | [构造](../StationaryWave/README.zh.md) · [Lean 定理](../../Migration/Carrier/StationaryWave.lean) | [核验记录](../StationaryWave/verification.json) |
| 周期波的负指数 | [证明](../CellIndex/README.zh.md) · [定理](../../Migration/Carrier/CellIndex.lean) | [核验记录](../CellIndex/verification.json) |
| 平稳波的四个雅可比场 | [证明](../JacobiModes/README.zh.md) · [定理](../../Migration/Carrier/PeriodicKernel.lean) | [核验记录](../JacobiModes/verification.json) |
| 周期逆算子与平均矩阵 | [证明](../PeriodicInverse/README.zh.md) · [定理](../../Migration/Carrier/CellInverse.lean) | [核验记录](../PeriodicInverse/verification.json) |
| 雅可比算子的定量谱隙 | [证明](../BlochGap/README.zh.md) · [定理](../../Migration/Carrier/SpectralGap.lean) | [核验记录](../BlochGap/verification.json) |
| 唯一的负特征方向 | [证明](../GroundMode/README.zh.md) · [定理](../../Migration/Carrier/GroundState.lean) | [核验记录](../GroundMode/verification.json) |
| 真实曲线的角宽变化 | [证明](../AngleSide/README.zh.md) · [定理](../../Migration/Carrier/WidthSide.lean) | [核验记录](../AngleSide/verification.json) |
| 弯曲能量的二阶变化 | [证明](../GraphEnergy/README.zh.md) · [定理](../../Migration/Carrier/EnergySide.lean) | [核验记录](../GraphEnergy/verification.json) |
| 角宽的能量屏障 | [证明](../EnergyBarrier/README.zh.md) · [定理](../../Migration/Carrier/Trapping.lean) | [核验记录](../EnergyBarrier/verification.json) |
| 全周期耗散下界与拉直 | [证明](../Straightening/README.zh.md) · [定理](../../Migration/Carrier/StraightLimits.lean) | [核验记录](../Straightening/verification.json) |
| 自由流的耗散与拉直 | [证明](../FrozenStress/README.zh.md) · [定理](../../Migration/Carrier/FreeStraightening.lean) | [核验记录](../FrozenStress/verification.json) |
| 法向力的直接线性化 | [证明](../GraphLinearization/README.zh.md) · [定理](../../Migration/Carrier/GroundEvolution.lean) | [核验记录](../GraphLinearization/verification.json) |
