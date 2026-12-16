# 自由弹性流迁移的复算数据

这份数据配合 [自由迁移的 Lean 项目](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/research/remaining-open-problems/OpenProblems/Migration) 使用。为了便于下载证明源码，压缩数据放在独立分支。此分支中的其他目录只是建立分支时的快照，最新证明请看上面的链接。

本目录含 76 个分片、逐片校验值和一个合并程序。请在希望保存压缩包的目录运行

```sh
python recover.py
```

在其他目录执行时请给出 `recover.py` 的路径。只需 Python 标准库，分片和 `segments.json` 应放在脚本旁。程序按文件名编号顺序连接，逐片和整体验证 SHA-256，最后检验 ZIP 内部的 CRC。已有同名文件且内容不同会停止。生成的文件名是 `Migration-Angle-Inputs.zip`，大小为 332027336 字节，校验值为

```text
f5a3838cc80a0fb3a9dc64c1c0b637158605fde638cdde34548a62be3702a6b0
```

压缩包内有 454 个时段的角度系数、标量多项式、有理数误差界、独立复算程序及其说明。每段的输入都是候选数据。将系数转换成 Lean 读取的整数后，证明文件还要对它们执行检验。散列值确认下载内容，不能代替数学检验。文件内部的时间顺序从编号 000 到 453，对应解析证明中的编号从 453 降到 0。
