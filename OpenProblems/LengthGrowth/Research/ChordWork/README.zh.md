# 两次区间平均与有限频率的误差

[长度恢复原稿](../LongChords/LengthRecovery.md) · [时间估计](../../LengthGrowth/ActualFlow/MovingAverage.lean)

## 从原位置取弦

逐一处理两个坐标。记 $A_h$ 是 $[x,x+h]$ 上的平均，$Z=X_y$，
$$
 Y(x)=\frac{X(x+h)-X(x)}h=A_hZ(x),\qquad P=A_hY.
$$
[`Recovery.Frame`](../../LengthGrowth/LongChords/FrameError.lean) 写明有限频率切片的输入，包括 $Z=V+\epsilon B_y+R$，速度 $qZ+U_0+\epsilon(U_1)_y$，局部弧长控制，误差和通量的平方代价，以及输运速度的总变差。$d$ 是统一的代价上界，可以吸收常数倍和 $\epsilon^2$。$0<\epsilon\le h\le1$，$C\ge1$。

[`avg_square` 与 `total_avg`](../../LengthGrowth/LongChords/DoubleAverage.lean) 是带权柯西估计和整周期积分不变性。`Frame.y_close`、`p_close`、`dp_fine` 把弦、平均值与 $V$ 的偏差和 $P_y$ 归结为同一个局部量，其平方积分不超过 $32Cd+8C^2\epsilon^2/h^4$。

## 变半径的代价

[`Frame.rate_bound`、`switch_bound` 和 `move_bound`](../../LengthGrowth/LongChords/ChordWork.lean) 分别控制固定半径的速度贡献、半径变化和两者之和。输运项用分部积分移去 $P_y$，余项由 $q$ 的局部总变差控制。对半径项使用
$$
 2P(Y(x+h)-P)=Y(x+h)^2-P^2-(Y(x+h)-P)^2.
$$
把第一项换成 $A_h(Y^2)$ 不改变整周期积分，于是只剩两个平方距离的差。两者都有相同的局部上界。取 $hh'=1/2$，得到
$$
 \left|\int_0^1\left(2P\,\partial_y A_h^2 X_t+
        \frac{2P}{h^2}(Y(x+h)-P)\right)dx\right|
 \le400 C^2(d+\epsilon^2/h^4).
$$
这是原稿第 2 节中用于恢复平方范数的估计。将该积分识别为移动观察量的时间导数、把切片输入从原曲线导出及取序列极限是不同的步骤。

## 复核

在 [LengthGrowth](../../lakefile.lean) 运行 `lake build LengthGrowth.LongChords.ChordWorkAudit`。本组 4 个模块通过 Lean 4.33.1 编译，无警告。依赖图共 181 个模块，未变动的依赖按哈希复用。[公理检查](../../LengthGrowth/LongChords/ChordWorkAudit.lean)覆盖本次导入的 `LengthGrowth.LongChords` 中 562 个声明，其中 393 个定理。仅允许 `propext`、`Classical.choice` 和 `Quot.sound`。
