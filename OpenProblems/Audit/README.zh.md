# 全仓库编译与公理核验

[最终清单](../Completion.zh.md) · [六个问题](../README.md) · [文稿遗漏核查](Scope.zh.md) · [分项核验](../Verification.zh.md) · [复核脚本](verify.py)

本报告对应 [Lean 源码版本 `935f53a`](https://github.com/qumiha151-wq/lemniscate-stability-lean/tree/935f53af9b769b190e441b84bb9a998770042a5e)。此后仅调整论文、说明、目录和核验材料。使用 Lean 4.33.1，Mathlib 版本为 `0df444a360eaa60ab8c11dca51a86af692955474`。

| 核验项目 | 结果 |
| --- | --- |
| 现行理论库 | 14 个工程，11,915 个模块，按模块名称去重 |
| 直接导入 | 19,349 条工程内及工程间依赖，其中 61 条跨工程。对象哈希差异为零 |
| Lean 输出 | 16 批，合计 435,807 个声明、290,754 个定理。每个库模块均在检查范围内 |
| 项目自行声明的公理 | 0 |
| 超出允许名单的公理依赖 | 0 |
| 独立入口 | 2 个专项审计，迁移的 454 段联合回放，旋转分支的 8 个复核模块。与库统计分开列出 |

## 各工程的结果

库名链接到各工程的配置，模块数或分卷号链接到逐项记录。不同问题的工程分别编译，交叉依赖由各自的 `lakefile.lean` 指定。

| 主题 | 库 | 模块记录 | 声明 | 定理 |
| --- | --- | ---: | ---: | ---: |
| 稳定性 | [Lemniscate](../../lakefile.lean) | [601](modules/Lemniscate.tsv) | 8,880 | 7,395 |
| 多重覆盖谱隙 | [LemniscateSpectrum](../../OpenProblems/LemniscateSpectrum/lakefile.lean) | [22](modules/LemniscateSpectrum.tsv) | 1,279 | 919 |
| 自相似分类 | [SolitonClassification](../../OpenProblems/SolitonClassification/lakefile.lean) | 4,751　[1](modules/SolitonClassification-01.tsv) [2](modules/SolitonClassification-02.tsv) [3](modules/SolitonClassification-03.tsv) [4](modules/SolitonClassification-04.tsv) [5](modules/SolitonClassification-05.tsv) | 290,886 | 187,360 |
| 长度增长 | [LengthGrowth](../../OpenProblems/LengthGrowth/lakefile.lean) | 2,167　[1](modules/LengthGrowth-01.tsv) [2](modules/LengthGrowth-02.tsv) [3](modules/LengthGrowth-03.tsv) | 28,995 | 21,649 |
| 非零转数低能极限 | [OneTurnFlow](../../OpenProblems/LengthGrowth/OneTurn/lakefile.lean) | [23](modules/OneTurnFlow.tsv) | 208 | 177 |
| 双扭线与两种低能极限 | [BernoulliFlow](../../OpenProblems/LengthGrowth/Bernoulli/lakefile.lean) | [121](modules/BernoulliFlow.tsv) | 1,668 | 1,253 |
| 质心逃逸 | [CentroidEscape](../../OpenProblems/CentroidEscape/lakefile.lean) | [159](modules/CentroidEscape.tsv) | 5,909 | 4,745 |
| 质心的解析无穷族 | [RadialCentroid](../../OpenProblems/CentroidEscape/Research/Radial/lakefile.lean) | [13](modules/RadialCentroid.tsv) | 120 | 104 |
| 自由流迁移 | [Migration](../../OpenProblems/Migration/lakefile.lean) | 3,757　[1](modules/Migration-01.tsv) [2](modules/Migration-02.tsv) [3](modules/Migration-03.tsv) [4](modules/Migration-04.tsv) | 94,236 | 64,453 |
| 稳定性与迁移 | [BernoulliBridge](../../OpenProblems/Migration/BernoulliBridge/lakefile.lean) | [6](modules/BernoulliBridge.tsv) | 29 | 26 |
| 相位与凸包 | [PhaseHullFlow](../../OpenProblems/Migration/PhaseHulls/lakefile.lean) | [73](modules/PhaseHullFlow.tsv) | 1,310 | 956 |
| 转角中心与圆盘 | [TurnCenterFlow](../../OpenProblems/Migration/TurnCenter/lakefile.lean) | [14](modules/TurnCenterFlow.tsv) | 361 | 291 |
| 正惩罚迁移 | [PenalizedMigration](../../OpenProblems/PenalizedMigration/lakefile.lean) | [185](modules/PenalizedMigration.tsv) | 1,520 | 1,101 |
| 非紧平移解专题 | [OpenTranslators](../../OpenProblems/OpenTranslators/lakefile.lean) | [23](modules/OpenTranslators.tsv) | 406 | 325 |

### 编译方法

本报告记录本地对 14 个工程的检查。仓库原有的 [GitHub Actions 工作流](../../.github/workflows/open-problems.yml)只覆盖其中 5 个工程，其运行状态单独显示在 GitHub 上。

采用按内容哈希决定复用范围的增量编译。先读取最终版本的源码、库配置和导入项。按依赖顺序核对源码 SHA-256、编译对象 `.olean` 的 SHA-256 和每个直接导入的对象哈希。缺失、变动或记录不一致的模块重新编译。最后重新读取全部 598,470,881 字节源码和 11,485,332,624 字节主编译对象，核对当前依赖图。未清空所有缓存重新构建。

| 逐模块记录中的来源 | 模块数 | 依据 |
| --- | ---: | --- |
| `root` | 601 | 本轮编译的原稳定性工程，含原稿所需的入口和公理审计 |
| `rebuilt` | 585 | 复核中重新编译或修复后重建的子工程模块，含跨工程的稳定性桥接 |
| `registry-current` | 581 | 本轮各专题的直接编译记录 |
| `registry` | 6,450 | 已存的专题编译记录，经源码、对象和导入哈希核对 |
| `metadata` | 3,698 | 已有对象的编译元数据及导入记录，经同样核对 |

另有 51 个模块使用现行依赖独立复编。51 个与主清单选用的对象逐字节相同。复编全部成功，统计仍按主清单去重。原工程有 579 条警告，子工程重建有 9 条，对照复编有 0 条。这些数字只统计对应的编译批次。警告记录、对照编译与外部输入见 [evidence.json](evidence.json)。

### 公理检查

[检查程序](Inspect.lean.in)遍历每个导入库模块的常量表，包含私有声明和编译生成的辅助项。它逐项运行 `Lean.collectAxioms`，记录所有公理的传递依赖，并单独计数 `isAxiom`、`isTheorem`、`isUnsafe`。同一模块可由不同入口导入。先要求各批次的记录一致，再只计算一次。

允许的公理只有 `propext`、`Classical.choice`、`Quot.sound`。逐项表最后八列以位掩码记录依赖组合，三项的权重依次为 1、2、4。`mask0` 表示不依赖公理的声明数，`mask7` 表示三项都用到的声明数。每行这八项之和必须等于该模块的声明总数。定理数包含中间结果与自动生成的定理，不能当作研究成果数。

另检查了现行库、根工程与分项工具的源文件，未发现以 `sorry` 或 `admit` 代替证明的情形。现行库有 7 个被 Lean 标记为 `unsafe` 的声明。对应 `Migration` 中 5 个模块的 `evalExpr` 读数操作。历史目录 `Migration/Native` 中有 222 个文件共 908 次 `native_decide`，未纳入现行库或联合回放的证明依据。九处 `constant` 搜索结果是字段或标识符。源文件筛查仅用于定位，公理结论来自实际的 Lean 检查。

## 库以外的文件

[其他 Lean 文件表](other.tsv)逐项列出 921 个文件的路径、类别和 Git 对象号。与库模块合计 12,836 个 `.lean` 文件。以下清单不将同一份证明的装配输入重复当成新定理。

- 14 个现行 Lake 配置通过格式转换检查。单独运行[质心专项审计](../CentroidEscape/Research/Analytic/AnalyticAudit.lean)和[角度能量审计](../PenalizedMigration/Research/AngleEnergy/EnergyAudit.lean)，分别检查 70 和 355 个声明。
- 5 个迁移回放入口共用固定轨道。核对 484 份生成源码、16 份核心源码及 480 对编译对象和日志。逐段核对 909 个结论的公理记录，再由 Lean 导入 454 个证书模块，重跑 7 个联合结论。[自由流复算](../Migration/KernelReplay/README.zh.md)与[惩罚流复算](../PenalizedMigration/KernelReplay/README.zh.md)使用不同的最终定理。
- 3 个旋转分支具体入口连同 5 个模块模式下的通用文件重新检查。复用两次 Linux 构建的 12,390 个公开输入。未从头生成两组各 4,000 步网格。[稠密性](../SolitonClassification/Research/PitchDensity/README.zh.md)、[闭合代价](../SolitonClassification/Research/BranchCost/README.zh.md)和[圆环](../SolitonClassification/Research/BranchAnnulus/README.zh.md)均有独立的具体定理。重放方法见[分支脚本](../SolitonClassification/PitchLinuxFollowup/Branch/verify.py)。
- 另列 5 个装配输入、230 个旧原生计算文件、3 个旧内核入口、2 个质心辅助文件和 657 个历史装配文件。保留出处，未将这些工具或旧构建方案重新编译。657 个历史装配文件核对了 Git 目录中的文件对象号，未在本地展开。其余 264 个文件逐一核对本地字节与 Git 对象。
- 三棵历史生产目录 `CentroidEscape/VerifiedCertificate`、`SolitonClassification/OriginalArchives246` 和 `SolitonClassification/VerifiedRotatingProfiles` 按 Git 目录对象另行保留，不在上述文件数内。没有重新生成旧数值证书。

## 旧核验记录如何对照

1,173 份带模块记录的 JSON 报告提供 16,149 次源码哈希引用。每次引用分别核对，同一模块可多次出现。

| 与现行源码的关系 | 次数 |
| --- | ---: |
| SHA-256 直接相同 | 15,356 |
| 仅换行符不同 | 350 |
| 旧总入口及后来增补导入的入口前缀 | 391 |
| 普通模块的早期版本 | 22 |
| 公理审计的旧版本 | 15 |
| 独立审计文件 | 2 |
| Mathlib 文件 | 13 |

其中 22 次旧源码引用涉及 18 个普通模块。另有 33 次相同源码对应不同编译对象的记录，合计 51 个模块参加对照复编。对旧版保留了声明名对照。仅凭名称或哈希无法判断两个数学陈述等价，论文结论另见[范围核查](Scope.zh.md)。

## 怎样复核

下载该研究分支的完整目录。在仓库根目录运行以下命令，需 Python 3.10 或以上。第一次只读取源码与保存的日志，无须安装 Lean。

```sh
python OpenProblems/Audit/verify.py
```

[summary.json](summary.json)列出各批导入项、哈希和总计。[logs.zip](logs.zip)保存 16 批 Lean 标准输出。[evidence.json](evidence.json)记录专项审计、原始证书输入的对照、联合结论与 51 个对照复编结果。[files.sha256](files.sha256)列出数据文件和复核程序的校验值。脚本核对源码、公开的辅助文件、导入图、各批输入摘要和日志中的逐模块结果。若缺少历史装配目录，可加 `--skip-archives`，脚本会明确报告跳过的文件数。

本次用脚本读取压缩日志和独立日志，两者汇总一致。对缺失或重复模块、额外公理、改写的源码或日志等 13 组异常输入，脚本全部拒绝。另用 Lake 在现有依赖上重跑 `OpenTranslators` 的 23 个模块，得到的公理日志与原记录逐字节一致。

要重新执行 Lean 公理检查，需安装 Git、elan 与 Lean 4.33.1，并准备各工程的 Mathlib 依赖。下面第一条仅构建并检查谱隙工程，第二条依次处理全部 14 个工程。若已完成构建，可把 `--build` 换成 `--check-axioms`。

```sh
python OpenProblems/Audit/verify.py --build --project LemniscateSpectrum
python OpenProblems/Audit/verify.py --build
```

`--project` 只限制新运行的 Lean 范围。源码和历史日志仍做完整核对。`--check-objects` 额外要求各工程 `.lake/build/lib/lean` 下的二进制对象与本次记录逐字节相同。编译环境、目录和平台可能影响二进制结果，通常不需要启用这一选项。专项回放依赖单独的原始输入，以上库命令不替代各专题的回放脚本。
