# 从六个局部截面证书到任意数据宽度

## 核查前协议（2026-12-18）

**问题。** 在已发现的矩阵上，核查可在 [Lean](../../theory/README.md) 内用统一证明处理的有限条件。五根取[初筛目标](../2026-12-18-borrowed-depth/README.md)，六、八根取[补充搜索](../2026-12-18-borrowed-small/README.md)给出的各自首份成功证书，九、十二、十五根分别取位移 $(2,0),(3,1),(4,0)$ 的[循环块](../2026-12-18-borrowed-larger/README.md)。数据源是这六份门表，允许任意多的其他线及任意外部可逆作用。结论限于严格归还模型中的至多四层 CNOT 匹配。此处只重核已知见证，不据此估计成功概率。

**方法。** 见[九线证书](../2026-12-18-borrowed-certificate/README.md)。共用 `refine` 的逐轮必要条件，查看收敛后的首尾匹配总数、只考虑两种行差时保留多少整层对、强制内部两端相容后又剩几对。分别检查每个预期中继 $x\to y$ 的四个端点是否被强制：U 中 $x\to p$、V 中 $q\to y$、LU 和逆推 RV 的两条外部路径。保留每一步的证书生成数据，作为写入形式证明的候选。凡是正确实现，原作用及其逆转置从两端走两步必须交于同一对行，故任一候选排除必须有可核查的相容性理由。若放松条件未能确定上述四个端点，应加强条件或改用其他证明。

**对照与资源。** 单线恒等必须保留空门表。十二线 $(3,0)$ 已有无借用位解，不能强制首层发送。三个小宽度检查得出的完整相容投影应与先前直接搜索相同。检查每个已知见证不被误删。外层至多 20 轮、每侧最多 10,000 个匹配、最多 $10^7$ 对。逐输入比较数据五层、借用四层的结果，包括全部借用输入；核对对偶积。CPython 3.12.3、标准库、Linux x86_64，基线 `19764c33fc408c009acd6d61750d634164249dce` 加源码快照，无随机抽样，异常或超时留痕。仓库根目录运行，输出 `profiles.jsonl`：

```sh
timeout 300 python3 apaper/code/borrowed_depth/profiles.py
```

## 结果及解释

退出码 0。[源文件快照](source.tar.gz)与 [profiles.jsonl](profiles.jsonl) 记录上述八次核查，均使用固定门表。按原始行序列出。收缩轮数为 `len(rounds)`，左右匹配数为 `matchings`；后两列分别是 `len(outer)` 和 `len(solutions)`。一份完整投影指定两层外部匹配在块内的部分和两侧中间端点的选项，外线编号不计。

| 目标 | 中继数 | 收缩轮数 | 左 × 右 | 行差检查后 | 完整投影 |
|---|---:|---:|---:|---:|---:|
| 单线恒等（对照） | 0 | 0 | 1 × 1 | 1 | 3 |
| 十二线 (3,0)（对照） | 4 | 3 | 34 × 34 | 3 | 3 |
| 五线 | 1 | 6 | 4 × 4 | 6 | 1 |
| 六线 | 1 | 2 | 106 × 106 | 30 | 1 |
| 八线 | 2 | 4 | 22 × 16 | 18 | 1 |
| 九线 (2,0) | 3 | 3 | 14 × 14 | 1 | 1 |
| 十二线 (3,1) | 4 | 3 | 34 × 36 | 1 | 1 |
| 十五线 (4,0) | 5 | 3 | 82 × 82 | 1 | 1 |

六份正例均为 `forced=true, direct=false`，唯一投影与预期相同。以第 4 行为例，$106^2=11236$ 对中，行差先留下 30 对，再检查两端和路径起点后剩一份。两份负对照均为 `forced=false, direct=true`，确有无借用解；十二线反例的门表见[另一次重放](../2026-12-18-borrowed-larger/shift.jsonl)。放松后的投影可以包含不可实现的局部选择，不能把保留项个数当成实际门表数。

## 证书与复核

仓库根目录运行下列命令。`emit_profile.py` 只读成功行，输出完整 Lean 文件。在[独立重建](../2026-12-18-borrowed-audit/replay-01.log)中，八行数据和以下五份源文件均逐字节相同：

```bash
set -eo pipefail
d=apaper/result/2026-12-18-borrowed-profile
for n in 5 6 8 12 15
do
  python3 -B apaper/code/borrowed_depth/emit_profile.py "$n" < "$d/profiles.jsonl" |
    cmp - "apaper/theory/Q1Grover/BorrowedProfile$n.lean"
done
```

九线改用[手写证书](../../theory/Q1Grover/BorrowedProfile9.lean)，只需头两轮过滤。八线用 `depth=1`，其他五块用 `depth=0`，均检查内部门另一端的可达性。参数 1 还要求再追一层伙伴。`Probe.Certificate.block` 在[通用证明](../../theory/Q1Grover/BorrowedProbeBlock.lean)中把列检查和强制路径转成 `Combine.Block`，允许任意嵌入和块外作用。`Profile5.block` 至 `Profile15.block` 的六项具体声明及[公理审计](../../theory/Q1GroverTest/BorrowedExact.lean)可在 `apaper/theory/` 用 `lake build Q1GroverTest.BorrowedExact` 重查。证明目标是所需路径和借用下界；不依赖 Python 过滤器的正确性，也未形式化表中全部统计量。

六块已足以证明[全 n 最坏宽度](../../theory/borrowed-width.md)。若要在每个固定 n 取得每一级预算，还用到[九线两中继证书](../2026-12-18-borrowed-spectrum/README.md)。
