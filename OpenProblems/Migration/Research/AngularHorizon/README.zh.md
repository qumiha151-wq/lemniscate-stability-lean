# 所有整数转数的角度延拓

[`reach`](../../Migration/Carrier/Ordinary/AngularHorizon.lean) 从光滑周期函数 $f$、整数 $n$ 和正数 $r$ 出发。假定初始切向量满足闭合条件
$$
 \int_0^{2\pi}r\,e^{i(nx+f(x))}\,dx=0 .
$$
给定 $T>0$，存在归一化时长 $h>0$ 和从 $f$ 出发的周期部分，使对应的物理时钟在 $h$ 处严格超过 $T$。

## 延拓为何会到达目标

- [`uniform_restart`](../../Migration/Carrier/Ordinary/WoundRestart.lean) 对 $|n|\ge1$ 同时给出两个数。达到 $T$ 前归一化时间至多为 $H$，每次重启都可以走同一段正时间 $\delta$。二者只依赖起点和目标，与已重启多少次无关。
- `Pathway.splice` 匹配周期部分的全部空间导数，并用两侧的积分恒等式验证接点上的时间导数。若重复超过 $H/\delta$ 次仍未到达目标，就与时间上界矛盾。
- `Pathway.extend` 保留给定的整段轨迹。转数为零时，通过 `zero_path` 使用已有的闭曲线证明。此时闭合条件保证长度下界。

这里的结论是角度方程延拓。将角度还原为初始参数下的平面曲线，还需验证位移守恒、时间变换和几何速度。

## 接续证明

[从闭曲线到整数转数，再回到平面](../TurningReconstruction/README.zh.md)由初始曲线确定转数，再证明位移守恒与法向速度公式。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Ordinary.AngularHorizonAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 403 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Ordinary/AngularHorizonAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Ordinary` 中 138 个声明，其中 116 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
