# 接缝时刻的法向速度

[`Passage.at_time`](../../Migration/Carrier/Junction/NormalPassages.lean) 对固定观察时刻 $t$ 和固定空间参数 $x$ 证明

$$
 \left.\frac{d}{ds}\right|_{s=t}
 \langle N(t,x),X(s,x)\rangle=-F(X(t))(x).
$$

这里求导时法向量固定为观察时刻的法向量。公式对整个开时间区间成立，包括两个接缝时刻，导数是双侧导数。

## 证明

1. [`Segment.faces`](../../Migration/Carrier/Junction/IntrinsicVelocity.lean) 将速度的连续延拓积分还原为位置差，证明延拓值是真实的单侧导数。空间导数的联合连续性又保证曲率、法向量和弯曲力连续，所以原方程可以延至每段两端。
2. [`FaceVelocity.jump`](../../Migration/Carrier/Junction/NormalPassages.lean) 证明同一方程的两段在接缝处的速度差是 $r(x)X_x$，其中 $r$ 连续。对法向投影而言，这个差为零。
3. `NormalMotion.join` 在相邻闭区间的并上证明投影可导。`free_passages` 将结论用于[整条拼接轨道](../AssembledFamily/README.zh.md)，保留无自交初值、严格的分离距离和长度极限。

**范围。** 该结果以相位分离、光滑自由参考流和可松弛的单周期解为前提。一般不能从法向投影有导数推出原参数下位置向量在接缝处可导。等速重参数化和正时间光滑性需另证。

## 接续证明

[弧长变化与接缝](../ArclengthRate/README.zh.md)通过两个切片的精确差分求弧长变化，整圈公式在接缝处也成立。

## 复核

在 [Migration](../../) 运行 `lake build Migration.Carrier.Junction.NormalPassagesAudit`。本组 3 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 816 个模块，未变动的依赖按哈希复用。[公理检查](../../Migration/Carrier/Junction/NormalPassagesAudit.lean)覆盖本次导入的 `MigrationGeometry.Carrier.Junction` 中 173 个声明，其中 108 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
