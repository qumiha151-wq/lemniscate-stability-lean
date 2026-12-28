# 输运项的尺度积分

[原稿公式（11）和（12）](../LongChords/PhaseThroughZeros.md) · [弦长微分](../../LengthGrowth/LongChords/ZeroWindow.lean) · [输运恒等式](../../LengthGrowth/LongChords/ZeroTransport.lean) · [尺度边界](../../LengthGrowth/LongChords/ZeroScale.lean)

用弦的左端点作积分变量，记弦长为 $h$。`Cap.dcorrection` 对穿过同一点的弦段平均求导，再扣除两侧原函数的导数。这一步在两个端点各产生一次负的端点代价。

令 $m q_y=L-\int L$，质量导数为 $-\int L$。`Cap.over_parts` 在周期内分部积分，`Cap.transport` 把输运和质量变化的贡献写成
$$
 h \frac{d}{dh}B(h)-\int \mathrm{weight}(h,w)\,L(w)\,dw .
$$
这里 $B$ 为 `Cap.book`，`Cap.book_cap` 给出 $|B(h)|\le(4/k)\int |L|$。`Cap.dbook` 和 `Cap.log_primitive` 证明在 $a\le h\le b$ 上按 $dh/h$ 积分，第一项恰为 $B(b)-B(a)$。因此相邻尺度区间的内部边界项严格抵消。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ZeroScaleAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 409 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ZeroScaleAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords.Recovery.Material.Zero` 中 1310 个声明，其中 990 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
