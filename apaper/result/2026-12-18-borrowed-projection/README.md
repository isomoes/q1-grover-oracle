# 投影行下界、最优表隔离与全期限门数

2026-12-19，[选型](../../synthesis/component-choice-2026-12-18.md) · [完整推导](../../theory/borrowed-projection.md) · [首次省门例](../2026-12-18-borrowed-tradeoff/README.md) · [受限构建](../2026-12-18-borrowed-audit/README.md)。

**结果。** 固定线号的八、九线边界矩阵在五层分别有 **11、12 门**的纯数据实现。即使给更多时隙和任意多根必须原样归还的借用线，也不能再降低门数。对同一目标的任意多个副本，下界相加，达到该下界的每张表都没有跨副本门，也不触碰借用位。任意规模结论由 [Projection.full_curve](../../theory/Q1Grover/Projection/Deadline.lean) 和 [rigid_family](../../theory/Q1Grover/Projection/Rigidity.lean) 支撑。这里检查证书的计算、门表生成和取等时的必要条件。

## 投影计数和实例复核

[预先记录的问题与范围](protocol.md)对应 [attempt-01](attempt-01/)。测前推导随[源码归档](attempt-01/source.tar.gz)保存，其 `apaper/theory/borrowed-projection.md` 已在工作区扩充，复核初始摘要应读包内版本。无相位 GF(2) CNOT，层为有向匹配；对每个输入实现指定的数据矩阵和借用位恒等。每门一次异或写入。取改变的完整行数 $q$，加上符合[两个条件](../../theory/borrowed-projection.md#1-一个可手算的不限深度下界)的互异新投影数 $r$。不允许把重复投影按出现次数计入。

| 对照 | [首轮逐行记录](attempt-01/workspace/stdout) | 结论 |
|---|---|---|
| 0–4 线全部可逆矩阵及全部列集 | 第 1–5 行 | 1、1、6、168、20,160 个矩阵，合计 323,931 个矩阵与列集组合。与逐门广搜距离比，无高估。 |
| 初始值、终态重用、重复标签与参数校验 | 第 6 行 | `(1,2,7,11,19)` 的 5 门表使重复收费的 6 门下界失效。另拒绝 10 个非法输入。 |
| 八、九线 | 第 7–8、69–70 行 | `lower=upper=11,12`。逆转置的首个最佳列集为 14、270；测前列集为 174、302。 |
| 120 组组合 | 第 9–68、71–130 行 | 8–15 根数据线、0–4 份、另借 0、1、3 根；逐一查期限 0、3、4、5、6、100，按 `columns_tested` 合计 11,744 个单位输入。 |
| 其他八线与五线对照 | 第 131–137 行 | 五个旧八线目标的四个变换方向中最佳下界均为 11，消去所得门表均用 12 门。初筛五线和第 7 类的界均为 7。 |

例如八线的 8 个改变行加上列集 14 对应的标签 `6,10,12` 正好为 11；第 7 行 `five` 逐层为 2、2、1、3、3 门。九线多一个标签 260 和一门。单块 `inputs` 合计 $6\times1024+2048+2\times32=8256$ 个全输入模拟项，含不同表对同一初值的检查。小规模的 `slack` 用原方向的全部列集；每个实际目标另查正向、逆、转置、逆转置。程序仅对生成的组合表作列检查。

## 每个最短门字的检查

[后续协议](rigidity-protocol.md)在已知首轮数据后制定。[rigidity.py](../../code/borrowed_depth/projection/rigidity.py) 用各单位输入的输出列代替行掩码，逐门广搜并与首轮的行广搜核对。在每条最短路径上累计路径数和使用过的无向边的并。每个目标按非对角支撑的连通分量划分，取四个方向上最佳下界；若取等，则边的并也必须不跨块。换位的两个方向和一对多余的跨块抵消门作控制。

| 线数 | 取等目标 | 到它们的最短门字 | 多块取等目标 | 到多块目标的最短门字 |
|---:|---:|---:|---:|---:|
| 2 | 5 | 5 | 1 | 1 |
| 3 | 127 | 301 | 13 | 13 |
| 4 | 7,377 | 51,649 | 529 | 1,345 |

摘自[第二轮第 1–6 行](rigidity-01/workspace/stdout)。没有发现取等且跨块的门。四线中 528 个多块取等目标有非空最短门字。第 7–10 行核对两组列集，11–15 行核对五个旧候选的上下界。单靠本轮数据无法判定这些候选能否少用一门；也不能从有限遍历推出一般直和定理。

## 五个旧八线目标的第十二门

在看到 11 与 12 的间隙后，依[追加协议](residual-protocol.md)测试 11 门的可行性。若用到任意一根额外恒等线，11 门会违反取等隔离。于是只需在原八根数据线上测试。每次对一个剩余矩阵逐一去掉所有可能的末门，在剩余预算内用新的方向和列集重新做投影计数，排除下界超出预算的分支。同一层相同矩阵只展开一次。没有用首次探索未完成的 27 个分片作排除依据。

| [原始输出](residual-01/workspace/stdout)行 | 目标 | 每轮展开矩阵数 | 末门检查数 | 11 门 |
|---|---|---|---:|---|
| 5 | 八线 14 门边界正对照 | 1、14、34、39、34、34、37、26、16、10、5 | 14,000 | 找到，重放相符 |
| 6 | 18 | 1、2、1 | 224 | 排除 |
| 7 | 09 | 1、8、19、9、4 | 2,296 | 排除 |
| 8 | 21 | 1、3、3、3、3、1 | 784 | 排除 |
| 9 | 23 | 1、2、1 | 224 | 排除 |
| 10 | 25 | 1、5、11、5、4、3、1 | 1,680 | 排除 |

五个旧目标合计展开 93 个矩阵，每个有 $8\times7=56$ 个末门，共 5,208 项。各方向下界会有不同的排除效果。前四行另核对 0–3 根线上全部 176 个可逆矩阵的最少门数与 172 个少一门预算。最后一行记录正常完成。结合五层已有构造，**这五个目标各自即使允许任意多根借用线和任意多层，也恰需 12 门**。这是投影定理和有限遍历合用的结论。另见[分片 18 的单列集证明](../../theory/borrowed-residual.md)。多块相加需要[另一个论证](../../theory/borrowed-surplus.md)。

## 运行和复现

基线 `19764c33fc408c009acd6d61750d634164249dce` 加各轮源码，Linux x86_64、CPython 3.12.3 标准库，无随机数。每轮都先在工作区运行，再从该轮快照解包到单独目录重放，输出逐字节一致。各次状态、命令、诊断、服务日志见表中目录；六次 `command_exit=0`，标准错误空，`high/max/oom/oom_kill/oom_group_kill` 全零。各组禁交换，一核，512 MiB 硬限，384 MiB 回收阈值。

| 输入 | 行数 | 工作区 `memory.peak`，字节 | 解包重放 `memory.peak`，字节 |
|---|---:|---:|---:|
| [首轮清单](attempt-01/inputs.sha256) | 138 | [10,047,488](attempt-01/workspace/resources) | [9,846,784](attempt-01/replay/resources) |
| [取等清单](rigidity-01/inputs.sha256) | 16 | [15,192,064](rigidity-01/workspace/resources) | [15,400,960](rigidity-01/replay/resources) |
| [末门清单](residual-01/inputs.sha256) | 11 | [8,425,472](residual-01/workspace/resources) | [8,318,976](residual-01/replay/resources) |

仓库根执行 `python3 -EB apaper/code/borrowed_depth/projection/audit.py`。[只读核查](../../code/borrowed_depth/projection/audit.py)不调用广搜或归档代码，核对各次输入、输出、资源和汇总；另从五层表求逆，模拟七个八、九线目标并重算各方向最佳证书。要重放原试验，先核对归档，再串行执行：

```bash
set -euo pipefail
base=$PWD/apaper/result/2026-12-18-borrowed-projection
C=apaper/code/borrowed_depth
for a in attempt-01 rigidity-01 residual-01; do
  t=$(mktemp -d "${TMPDIR:-/tmp/opencode}/projection.XXXXXXXX")
  tar -xzf "$base/$a/source.tar.gz" -C "$t"
  case $a in
    attempt-01) seconds=180; file=check.py ;;
    rigidity-01) seconds=240; file=rigidity.py ;;
    residual-01) seconds=300; file=residual.py ;;
  esac
  (
    cd "$t"
    bash "$C/verification/limited.sh" "$t/log" "$seconds" 512 python3 -EB "$C/projection/$file"
    test ! -s "$t/log/stderr"
    cmp "$t/log/stdout" "$base/$a/workspace/stdout"
  )
done
```

重放检验归档可复算性。两次调用同一检查器仍可能有共用错误。Lean 验证的是模型推论；程序实现、枚举计数和实测峰值各自由上述记录支持。
