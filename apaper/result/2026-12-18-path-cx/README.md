# 单向链远程 CNOT：组件选型核查

## 运行前协议（2026-12-18）

- **问题。** [首篇选题标准](../../synthesis/first-paper-scope-2026-12-18.md)要求一个能独立比较的组件族。[模型与预测](../../theory/path-cx.md) §§1–4 给出中间线或边为中心的候选门表、逐边次数和下界。本轮检查实现是否符合接口，以及无模板约束的精确搜索是否给出更短门表或遗漏的 Pareto 向量。书面证明、有限搜索和量子仿真分别判定。
- **边界。** 固定 d+1 根线的生命周期为整个门表；每条边 i 就是从 i 到 i+1 的一个 CNOT。无额外工作位、换线、测量、优化器、调度或随机种子。端点与 D 任意，Z 初末为零，P 初末为加态，保持严格振幅。输入准备、参考系统和理想对照门都排除在组件计数外。只比较每条边的次数和门数。
- **实例。** 先做 `smoke`（d = 1…3），检查空串、单中继以及 ZP/PZ。再做 `full`：穷举 d = 1…6 的全部 364 个标签串。无模板搜索的最宽层有 2²¹ 个单位下三角矩阵。对 d ≤ 5 的全部 121 个串额外做多目标搜索；该上限控制每个状态需要保存的不可比向量总数。
- **主观测量。** `predicted` 为公式扫描的最小门数，`bfs` 为独立广度优先搜索的最少门数，要求逐行相同。`profiles` 记录候选中互不支配的逐边次数，`search_profiles` 为多目标搜索的对照，要求集合相同，超出范围填空。另记忽略不同边相互约束所得的局部下界 `local_bound`；例如 PPZZ 的区分预测是 13 对 11。局部下界不充当电路实现。
- **独立对照。** Python 分别实现位串逐门重放和二元矩阵最短路。搜索从恒等矩阵出发，用所有有向相邻门扩展；接受条件为在输入非 Z 列、输出非 P 行的子矩阵上等于目标。搜索不以公式剪枝。多目标搜索到同一矩阵时只丢弃已被另一条路径逐坐标支配或相等的次数向量；拼接相同后缀保持该序，队列为空时停止。对每个串还原一条最短路并按位串重放。
- **正确性控制。** 对每个允许的中心重放完整门表，逐个合法比特串检查所有非 P 输出和单射性，并与预测逐边次数比对。另用 Qiskit `Statevector` 将端点和每个 D 与独立参考位制成 Bell 对，Z、P 按接口准备，和直接施加理想端点 CNOT 的输出逐振幅比较。绝对误差上限 10⁻¹²，禁止逐列忽略相位。先确认把 `010` 错用于 D 能被检出，并确认在正确 D 实现末尾额外加 Z 相位能被参考态检查检出。负对照门不进入搜索空间。
- **停止与决策。** 每个命令限 180 秒。控制失败即停止并标无效；任一合法反例均保留并重审定理或代码；超时仅报告未完成。全部通过只支持上述范围内的一致性。若已有同条件等价结果，独立测试通过也不保留优先权主张。
- **复现环境。** 基线 `19764c33fc408c009acd6d61750d634164249dce` 之上的本地新增文件，Linux x86_64，CPython 3.12.3，uv 0.14.0，Qiskit 2.6.2，依赖见[版本锁](../../code/path_cx/requirements.txt)。入口 `apaper/code/path_cx/check.py`。以下命令从仓库根目录执行，先安装独立环境。

```sh
uv venv --python 3.12.3 apaper/code/path_cx/.venv
uv pip sync --python apaper/code/path_cx/.venv/bin/python apaper/code/path_cx/requirements.txt
timeout 180 apaper/code/path_cx/.venv/bin/python apaper/code/path_cx/check.py smoke
timeout 180 apaper/code/path_cx/.venv/bin/python apaper/code/path_cx/check.py full
```

将标准输出按命令分别保存为 `smoke.jsonl` 与 `full.jsonl`。保留任何失败尝试，重试用新文件名。

## 初次结果（2026-12-18）

两次运行均在 180 秒内完成，退出码均为 0；未重试，未剔除样本。[smoke.jsonl](smoke.jsonl) 第 18 行汇总 13 个串、31 份构造、13 组向量集合。它们在 [full.jsonl](full.jsonl) 中重复，下面只统计后者（第 372 行汇总）。两次第 1 行的负对照最大误差分别为 0.3535533905932737（数据错误）和 0.7071067811865474（相位错误），均超过阈值。正确构造的最大逐振幅误差均为 0.0。

| d | 标签串 / 与 BFS 一致 | BFS 遍历矩阵 | 构造门表 | 搜索确认的 Pareto 集合 | `local_bound` 偏低的串 | 最大低估门数 |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 / 1 | 2 | 1 | 1 | 0 | 0 |
| 2 | 3 / 3 | 8 | 5 | 3 | 0 | 0 |
| 3 | 9 / 9 | 64 | 25 | 9 | 0 | 0 |
| 4 | 27 / 27 | 1,024 | 105 | 27 | 2 | 1 |
| 5 | 81 / 81 | 32,768 | 405 | 81 | 14 | 2 |
| 6 | 243 / 243 | 2,097,152 | 1,485 | 未运行 | 67 | 3 |
| 合计 | 364 / 364 | — | 2,026 | 121 | 83 | 3 |

`full.jsonl` 每个 `labels` 行记录宽度 d+1 对应的完整门表（`E` 为边中心、`V` 为线中心）和一份独立最短路 `witness`。例如第 10、12 行 `ZP` 与 `PZ` 分别是 5、7 门，第 26、34 行 `ZDP` 与 `PDZ` 是 8、11 门。第 83 行 `PPZZ` 的 `predicted` 和 `bfs` 均为 13，搜索得到 (1,2,4,4,2) 和 (2,4,4,2,1)。两者之和各为 13；(1,2,4,2,2) 虽然只用 11 门且通过局部检查，却没有任何可行向量逐坐标不超过它。原因见[理论 §5](../../theory/path-cx.md)。

`local_bound` 具体为 $2d+2\sum_i a_i b_i-[\exists j:a_j=b_j=0]$，计入了“至多一条边只用一次”，忽略其余跨边约束。该列与最优值的差额衡量下界的松紧，不能解释成相对某份可运行基线节省了门。

## 补充协议（2026-12-18，初次结果后、补充核查前）

初次搜索后给出了[预算条件和删 D 列举法](../../theory/path-cx.md)。为检查推论和加权扫描的实现，追加一次确定性审计，保留初次数据与停止条件。对 `full.jsonl`：

1. 重算汇总表，检查每个距离的串无缺失或重复，逐门表重算次数，用成对比较重新去掉被支配项。用删 D 后的相邻 `ZP` 独立选择中心，要求向量集合和每个总门数与记录完全一致。
2. 对 d ≤ 5 各串，遍历每条边预算在 {0,1,2,3,4} 的所有组合，比较单边与成对条件和 `search_profiles` 所判定的可行性。预算 4 足以容纳所有构造的单边次数。
3. 对 d ≤ 5 各串，遍历边价在 {0,1,3} 的所有组合（包括全零），比较 `synthesis.costs` 选择的价格、所选门表实际计费与 `search_profiles` 点积最小值；核对第 30 行 `PZD` 的加权选择。d = 6 不补做多目标搜索。

复用同一批小实例，属于推导后的实现一致性检查。命令限 180 秒，任何不符即停止，保留首个反例并重审相应结论。运行命令（仓库根目录）：

```sh
timeout 180 apaper/code/path_cx/.venv/bin/python apaper/code/path_cx/audit.py apaper/result/2026-12-18-path-cx/full.jsonl
```

## 补充审计结果（2026-12-18）

`audit.py` 在 180 秒内结束，退出码 0。[audit.jsonl](audit.jsonl) 第 1–6 行复算了上表，第 7 行汇总：删 D 后的列举与 **364** 个串的构造向量一致；以独立搜索向量为准的 **271,205** 组预算判定和 **22,143** 组价格选择全部一致。两个组合数分别是 $\sum_{d=1}^{5}3^{d-1}5^d$ 和 $\sum_{d=1}^{5}3^{d-1}3^d$。对 d=6 的 243 个串，删 D 列举仅与全部中心构造核对，最短长度另有 BFS 对照。

例如 [full.jsonl](full.jsonl) 第 30 行 `PZD` 的两组 `search_profiles` 为 (1,4,4,2) 和 (2,4,2,2)。单价 (3,1,1,1) 与它们的点积分别为 13 和 14；选到的 `E0` 门表长 11。这里使用人工给定的价格，未估计器件误差或时间。审计重复使用初次搜索数据，没有增加独立实例数。

## 综合器核查协议（2026-12-18，补充审计后、综合器核查前）

前两次检查将预算和价格分开处理。现在检查 [solve.py](../../code/path_cx/solve.py) 能否**同时**处理两者，并给出可独立复核的失败原因。使用[理论 §2 的中心区间](../../theory/path-cx.md)，测试输入仍是同一次 `full.jsonl` 中 d≤5 的 121 个串，参考解只取无模板搜索的 `search_profiles`。

1. 先测 d=1、`PZD` 加上边 2 的紧预算、`PPZZ` 两条边冲突和非法输入。故意破坏一个价格和一个冲突证书，确认核查程序拒绝。控制失败则停止。
2. 对 d≤4 遍历预算 $\{0,1,2,3,4\}^d$ 与价格 $\{0,1,3\}^d$ 的笛卡尔积。对 d=5 仍穷举全部预算，固定价格 (3,1,1,1,1)。此外对 d≤5 的所有串，在无限预算下穷举上述价格，并核对 `minimal_centers` 恰好对应全部互不支配向量且无重复。
3. 有解时，重新计数、检查上限，并与已逐振幅检验的同中心门表逐门比较；将 `(加权费用, 门数)` 与所有符合预算的参考向量的字典序最小值比较。无解时，证书的一个或两个位置均须低于其报告的阈值，每个参考向量须满足至少一个阈值。若用两条边，单独保留其中任一条的预算必须仍可行。
4. 任何差异均保留首个反例，超时或对照失败则标记未完成。此次测试只评估程序实现；不借 d≤5 的参考结果外推任意长度。命令从仓库根目录运行，标准输出另存，限制 180 秒：

```sh
timeout 180 apaper/code/path_cx/.venv/bin/python -m apaper.code.path_cx.check_solver apaper/result/2026-12-18-path-cx/full.jsonl
```

## 综合器核查结果（2026-12-18）

退出码 0，限时内完成。[solver.jsonl](solver.jsonl) 第 1 行记录控制通过。`PZD` 加上预算 (4,4,2,4) 后 `E0` 被排除，最低费用从 13 升至 14，改选长 10 的 `V3`。`PPZZ` 在预算 (4,2,4,2,4) 下返回边 (1,3) 和阈值 (4,4)，表示这两条边中至少一条须能用四次。单独给边 1 或边 3 两次的上限各自可行。

第 2–6 行依次为 d=1,…,5。逐列相加如下；每组计一次调用，一个不可行输入仅统计所返回的一份证书。

| 输入 | 有解且最优 | 单边证书 | 两边证书 | 合计 |
|---|---:|---:|---:|---:|
| 有上限，d≤4 价格全枚举，d=5 价格固定 | 116,754 | 1,529,589 | 4,722 | 1,651,065 |
| 无上限，d≤5 价格全枚举 | 22,143 | 0 | 0 | 22,143 |

带上限的总调用数为 $\sum_{d=1}^4 3^{d-1}15^d + 3^4 5^5$，含重复使用同一预算的不同价格。对 d≤5 的 121 个串，紧凑列表与搜索所得向量逐一相同。以上核查包含同一搜索结果上的多次确定性比较，不应当作独立样本来估计正确概率。

## 形式化证据、快照和复现

- [书面模型 §7 的声明表](../../theory/path-cx.md#7-已核验的命题)给出逐项对应。`Q1Grover.PathCX.Layout.Correct.low_right` 的前提是 d>0 的合法布局、对所有合法标签正确的门表、边号 j<d 且该边次数小于右界；结论包括每一条更早的边均达到左界。`cutBounds_iff` 刻画可行上限，`word_correct` 和 `word_count` 核验构造，`pareto_iff`、`Gap.unique` 等核验最小向量集合；`correct_iff_coherent` 将标签判据与无相位置换的系数语义联系起来。实验标签、线号、门序和预算分别对应布局、自然数坐标、按时间顺序的边号列表和逐坐标上限。
- [初始快照](source.tar.gz)保留最初的 `synthesis.py`、`search.py`、`check.py` 和两份依赖文件。[补充快照](followup.tar.gz)另存 `audit.py`、`solve.py`、`check_solver.py`、书面证明、四个 `PathCX` 模块、测试、构建入口及依赖锁。两份归档都使用仓库相对路径；共 20 个成员与本次工作区相应文件逐字节一致。版本由上面的基线提交加这两份源码快照确定。原始输出、两份归档及各成员的哈希见 [SHA256SUMS](SHA256SUMS)。
- 在 `apaper/theory/` 运行 `lake build` 成功（761 项构建任务）。Lean 4.31.0，Mathlib v4.31.0，提交 `fabf563a7c95a166b8d7b6efca11c8b4dc9d911f`。另在基线副本上展开两份快照，复用已锁定的第三方依赖，重新构建项目模块及测试也通过。[公理审计](../../theory/Q1GroverTest/Axioms.lean)和[实例审计](../../theory/Q1GroverTest/PathCX.lean)检查所列声明的依赖仅含 `propext`、`Quot.sound`、`Classical.choice` 或其子集。没有把 Python、Qiskit 或归档输出当成 Lean 证明。
- 在该副本中新建 Python 环境，按锁文件安装依赖，分别重跑 `smoke`、`full`、`audit` 和 `check_solver`。四条命令的退出码均为 0，`cmp` 确认四份输出与上面的同名记录逐字节一致。两次运行使用同一台机器。

在仓库根目录检查本次记录：

```sh
sha256sum -c apaper/result/2026-12-18-path-cx/SHA256SUMS
```

只想从快照重建时，从仓库根目录执行以下命令。`out` 应指向新的临时目录，避免覆盖现有源码或记录。首次安装第三方 Lean 依赖可参照[构建说明](../../theory/README.md#build)。

```sh
record="$PWD/apaper/result/2026-12-18-path-cx"
out="$(mktemp -d)"
git archive 19764c33fc408c009acd6d61750d634164249dce apaper/theory | tar -xC "$out"
tar -xzf "$record/source.tar.gz" -C "$out"
tar -xzf "$record/followup.tar.gz" -C "$out"
cd "$out"
mkdir -p artifacts
uv venv --python 3.12.3 apaper/code/path_cx/.venv
uv pip sync --python apaper/code/path_cx/.venv/bin/python apaper/code/path_cx/requirements.txt
py=apaper/code/path_cx/.venv/bin/python
timeout 180 "$py" apaper/code/path_cx/check.py smoke > artifacts/smoke.jsonl
timeout 180 "$py" apaper/code/path_cx/check.py full > artifacts/full.jsonl
timeout 180 "$py" apaper/code/path_cx/audit.py artifacts/full.jsonl > artifacts/audit.jsonl
timeout 180 "$py" -m apaper.code.path_cx.check_solver artifacts/full.jsonl > artifacts/solver.jsonl
for name in smoke full audit solver; do
    cmp "artifacts/$name.jsonl" "$record/$name.jsonl" || exit 1
done
cd apaper/theory
lake build
```
