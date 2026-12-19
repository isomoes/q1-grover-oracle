# 第 7 类直和的五层门数：穷举记录

2026-12-19，沿用 12-18 批次目录。[运行前协议及修订](protocol.md) · [书面证明与符号](../../theory/borrowed-penalty.md) · [工作源码](../../code/borrowed_depth/penalty/)

**问题。** 固定五线矩阵 `(12,31,26,28,24)`，允许任意外部可逆作用，最终分块对角。五层全连接、固定标签 CNOT 匹配能否在这五根线上只占用至多 17 个端点？逐块端点数下界 18 若成立，则纯数据 $k$ 副本至少 $9k$ 门。这里的 1655 是此前未留档的只读探索所得的事后复现目标；早期错误筛选及更强费用试算见协议。此次保留全部低费记录，不向未成路径的跨块门收费。

## 运行与重放

Linux x86_64，CPython 3.12.3 标准库，[实际环境](attempt02/environment)。基线 `19764c33fc408c009acd6d61750d634164249dce` 加各次目录中完整 `.py` 快照。输入、两份门表均内置，四层表来源为 `apaper/theory/Q1Grover/BorrowedSharp.lean` 的 `table`。无随机数或第三方求解器。仓库根目录原命令如下，运行器拒绝覆盖旧目录：

```sh
python3 -B apaper/code/borrowed_depth/penalty/run.py attempt01
python3 -B apaper/code/borrowed_depth/penalty/run.py attempt02
```

| 尝试 | 运行器退出 | 控制 / 主枚举 / 审计 | 解释 |
|---|---:|---|---|
| [attempt01](attempt01/) | 1 | 1 / 未运行 / 未运行 | [覆盖断言失败](attempt01/controls.stderr)，不作证据。双侧同初态两层可达的样本缺少仅一端变化的内门。 |
| [attempt02](attempt02/) | 0 | 0 / 0 / 0 | [补充单侧控制](attempt02/controls.jsonl)后通过，[主枚举](attempt02/enumerate_pairs.jsonl)与[只读复核](attempt02/audit.jsonl)一致。 |

每步在尝试目录运行，限 120 秒。`.cmd`、`.exit`、`.stderr`、`.jsonl` 分别为命令、退出码、标准错误和标准输出。第二次仅补充控制，未改主枚举、费用、审计和输入。单独复制 `attempt02/` 即可在其中运行以下命令，无需仓库或网络。前两条重算并将输出与存档逐字节比较，最后一条从存档独立重算，不写文件；已单独试运行最后一条，退出 0。使用 Bash 的 `pipefail` 使上游失败也可见。

```bash
set -o pipefail
python3 -B controls.py | cmp - controls.jsonl
python3 -B enumerate_pairs.py | cmp - enumerate_pairs.jsonl
python3 -B audit.py
```

已在 `attempt02/` 另用 `bash -o pipefail -c 'python3 -B controls.py | cmp - controls.jsonl'` 和 `bash -o pipefail -c 'python3 -B enumerate_pairs.py | cmp - enumerate_pairs.jsonl'` 重放，均退出 0。两次尝试的源快照逐文件比较仅 `controls.py` 有差异。

## 检查内容与结果

1. **真实门控制。** 两内两外每层 25 种，直接模拟全部 625 个两层组合；按内部匹配和路径归入 25 个描述。逐组比较截面内行、外线两个分量各自非零值集合的相等性，检查费用不超真实端点数。第三层对去重后的真实截面与描述遍历全部匹配，单侧检查 6125 次，其中 96 次为内门只改一个分量；另有 3775 次双侧相容检查，其中 956 次含外外门、零次为单端可见内门。所有必要条件均接受这些真实样本。五线、六线见证共检查 32+64 个输入，含借用位两种初值。
2. **全枚举。** 每侧 133651 个描述；最多改变一个分量的逐行条件留下 37722 对。原始文件前 1655 行格式为 `[端点下界,左描述,右描述,通过的条件名列表]`。每个描述为 `[第一内部匹配,第二内部匹配,路径列表]`，右侧从输出倒推。路径三元组末位 0 表示原方向，1 表示对偶。末行是总表、四层相等截面对、上界门表。`histogram` 的 15、16、17 分别为 97、52、1506，和为 1655；更低费用为空。可在尝试目录复算：

```sh
awk 'NR<=1655 {n[substr($0,2,2)]++; if(/loose/) l++} END {print n[15],n[16],n[17],l}' enumerate_pairs.jsonl
```

输出 `97 52 1506 16`。同一批低费对上各条件独立筛选，均不额外收费：

| 条件 | 允许的支持 | 幸存对数 |
|---|---|---:|
| `external` | 无兼容内门时，要求在两侧外线边际集合中 | 0 |
| `union` | 外线集合加截面内行，不检查伙伴 | 0 |
| `spare` | 一层行、截面内行及一层两行和，求和至少一端为未用路径的首层空位 | 0 |
| `forced` | 只从首层空位中扣掉无互补引用的路径起点 | 0 |
| `idle` | 首层所有空位均可参与求和的指定一端 | 0 |
| `loose` | 一层任意两行均可求和 | 16 |

3. **独立审计。** `audit.py` 不导入主程序。它从有向边组合构造匹配、递归枚举路径并分配实际外线、将双标签打包后逐门模拟。以位集合计算每行两种相等条件的并，再对五行取交，避免复用主程序的 32 种键及去重逻辑。对照完整直方图、每个低费描述对及通过的条件、多重度、唯一四层相等对、目标逆转置和两份门表。支持集合和中层伙伴用另一份实现重算。两程序仍共用同一数学模型；小宽度控制只检查实现，任意外部宽度靠书面投影论证。

## 判断

采用 `idle` 作为证明条件。`loose` 的 16 对说明这个更弱的检查不足，未得到真实低费电路。四层相等对唯一，强制一根独占的恒等外线。由[书面证明](../../theory/borrowed-penalty.md)逐块相加及上界门表并行，对每个 $k\ge1$：

| 作用 | 总线数 | 层上限 | 最少 CNOT |
|---|---:|---:|---:|
| $M^{\oplus k}$ | $5k$ | 5 | $9k$ |
| $M^{\oplus k}\oplus I_b,\ b\ge k$ | $5k+b$ | 4 | $12k$ |

故门差为 $3k$。没有对 $k$ 作经验截断。本次只复核第 7 类代表，证据为有限计算与数学推导，不包含新的 Lean 检查。

## 后续形式证明（独立于上述运行）

[`sharp`](../../theory/Q1Grover/Penalty/Sharpness.lean) 对同一 $M^{\oplus k}\oplus I_b$ 给出完整预算判据：四层当且仅当 $b\ge k$ 且 $g\ge12k$，五层对任意 $b$ 当且仅当 $g\ge9k$，其中 $g$ 为门数上限。[`ambient_tight`](../../theory/Q1Grover/Penalty/Bound.lean) 还说明五层取到 $9k$ 门时每块恰占 18 个端点，所有借用线逐层空闲。四层使用[分配定理](../../theory/borrowed-factorization.md)。

Lean 独立检查逐行描述。其 `spare` 在两行和中允许的首层位置对应上表 `forced`，费用只计首层内部端点、强制路径起点、第二层非空端口及中层变化位置。这里的 Python `idle` 保留全部首层空位，并按原始描述的全部路径收费。1655 对和各项幸存数均为程序统计。见[证明与计费对照](../../theory/borrowed-penalty.md)及[证明重建记录](../2026-12-18-borrowed-audit/README.md)。
