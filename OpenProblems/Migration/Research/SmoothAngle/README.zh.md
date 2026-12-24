# 度量角下的时空联合光滑性

[`Level`](../../Migration/Carrier/OppositeHeat/SmoothAngle.lean)同时记录导数商 `u`、应力 `W`、尺度 `c` 和位置 `P` 的所有空间导数。第 `j` 层要求这些导数在开时间区间上对时间和空间联合 `Cʲ`。[`initial_level`](../../Migration/Carrier/OppositeHeat/SmoothAngle.lean)只用已证明的角向正则性和 `Pₓ=W/c` 启动归纳。

假设已经达到第 `j` 层。[`Level.anchor`、`Level.clock` 和 `Level.speed`](../../Migration/Carrier/OppositeHeat/SmoothAngle.lean)依次使用转折点的非零斜率、一圈平均以及带初值的空间原函数恢复时间系数和速度。这些步骤均保留第 `j` 层正则性。

[`Level.next`](../../Migration/Carrier/OppositeHeat/SmoothAngle.lean)将四条方程同时向前推进一阶。导数商满足 `uₜ=Jₓ`，应力满足 `Wₜ=JW`，尺度和位置的时间导数由同层数据给出。空间导数和时间导数的交换使用已经证明的积分恒等式。

[`angular_smooth`](../../Migration/Carrier/OppositeHeat/SmoothAngle.lean)由此得到任意 `t<0` 上的联合无穷光滑性。这里始终使用同一个解。原坐标的恢复还需要处理水平应力的零点。

## 接续证明

[有时间参数的光滑除法](../TransverseDivision/README.zh.md)证明一般的光滑除法引理，只要求待恢复的商连续，且分母在零点处具有非零空间导数。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.OppositeHeat.SmoothAngleAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 1131 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/OppositeHeat/SmoothAngleAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.OppositeHeat` 中 84 个声明，其中 70 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
