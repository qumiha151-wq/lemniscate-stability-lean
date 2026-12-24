# 固定观察点的精确参照图像

原来的局部比较让相位和比例随横坐标一起变化。现在对每个观察点只选一张图像，整条曲线都与它比较。这样，方程中不会出现由参数变化产生的残差。

## 固定比例和相位

设 `V` 满足普通弹性图像方程，空间比例 `b≠0`，在水平位置 `c` 固定相位 `a` 和竖直平移 `z`。定义

`W(t,x)=z+b V(t/b⁴,a−(x−c)/b)`。

[`Trial.spatial_freeze` 和 `Trial.rescale`](../../Migration/Carrier/RelativeGraph/FrozenGraph.lean)证明正阶空间导数的比例为 `b(−1/b)ʲ`，且 `W` 精确满足同一方程。[`of_periodic` 和 `level`](../../Migration/Carrier/RelativeGraph/FrozenGraph.lean)分别接入已构造的周期图像和无波动时的常值图像。

## 观察点沿曲线移动时

[`slope_time`](../../Migration/Carrier/RelativeGraph/FrozenGraph.lean)把高度方程在两个正时刻之间积分，再对横坐标求导。因而不需要预先假设混合偏导数可以交换。[`Trial.speed_derivative`](../../Migration/Carrier/RelativeGraph/FrozenGraph.lean)从图像的空间正则性验证速度的空间导数联合连续。

[`Trial.path` 和 `Trial.tangent_path`](../../Migration/Carrier/RelativeGraph/FrozenGraph.lean)给出任意可微路径上的高度与斜率变化，为[运动能量估计](../TransportedHeight/README.zh.md)提供参照项。实际位置和切线的导数仍由闭曲线流给出。

## 接续证明

[闭浸入曲线与图像的直接比较](../ImmersedComparison/README.zh.md)从曲线的运动方程导出相对高度估计，允许同一横坐标对应任意多个点。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.RelativeGraph.FrozenGraphAudit`。本组 2 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 48 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/RelativeGraph/FrozenGraphAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.RelativeGraph` 中 306 个声明，其中 204 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
