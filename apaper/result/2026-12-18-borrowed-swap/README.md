# 五时隙置换：从原门表删门与有向图综合

2026-12-18 UTC。[组件选型](../../synthesis/component-choice-2026-12-18.md) · [结构定理](../../theory/borrowed-swap.md) · [首轮协议](protocol.md) · [追加核查](validation-protocol.md) · [校验清单](SHA256SUMS)

**结论。** 对固定线号、至多五层的纯 CNOT 置换实现，可以只删门，保留每对换位原时隙、原方向的三个交替门。主证明见 [`traces`](../../theory/Q1Grover/Swap/Trace.lean) 和 [`extract`、`temporal_iff`](../../theory/Q1Grover/Swap/Feasibility.lean)。[实现](../../code/borrowed_depth/swap/solve.py)在总宽度 0 至 6 的 58,781,387 份原门表上均能提取这样的子表。四线以内另以全局子集穷举逐份核对极小子表数和最小费用。时变许可集合与静态图的比较均符合预期。

**范围。** 五个时隙都有编号，允许空层，层内是不交的有向门，不计书写顺序。N 含所有固定点，输出 i 取输入 `p[i]`，所有输入任意。有向边许可可以冲突，实际选用的门必须形成匹配。只删门时禁止移动时隙、换线或反向。时隙 t 从 0 起，带权核查采用 $w_t(i,j)=(3t+5i+7j+2ij+1)\bmod11$。`minimal_count` 数全部包含极小的实现，允许存在零价冗余门。实验不涉及测量、初态承诺或器件时延。

## 两轮记录

基线 `19764c33fc408c009acd6d61750d634164249dce` 叠加各次源码。Linux x86_64，CPython 3.12.3 标准库，Lean 4.31.0、Mathlib v4.31.0 及[锁文件](../../theory/lake-manifest.json)。无随机数。同一机器，分别在仓库根和只含程序快照的新副本执行 `SWAP_WORKERS=18 bash apaper/code/borrowed_depth/swap/run.sh NEW_DIR`。控制和汇总各限 120 秒，主任务各限 1800 秒。

| 轮次 | 源码和输入 | 工作区 | 独立解包 |
|---|---|---|---|
| 01 | [源码](attempt-01/source.tar.gz) · [哈希](attempt-01/inputs.sha256) | [输出](attempt-01/workspace/) · [日志](attempt-01/workspace.log) · [退出 0](attempt-01/workspace.exit) | [输出](attempt-01/replay/) · [日志](attempt-01/replay.log) · [退出 0](attempt-01/replay.exit) |
| 02 | [源码](attempt-02/source.tar.gz) · [哈希](attempt-02/inputs.sha256) | [输出](attempt-02/workspace/) · [日志](attempt-02/workspace.log) · [退出 0](attempt-02/workspace.exit) | [输出](attempt-02/replay/) · [日志](attempt-02/replay.log) · [退出 0](attempt-02/replay.exit) |

每轮含控制、小宽度、五线、六线 16 片和汇总，共 20 份 JSONL。每项另存同名 `.exit`、`.stderr`。四次执行均全部退出 0，诊断为空；同轮两份目录逐字节一致。两轮的共同记录也逐字节一致。下面按第二轮报告，每份实例只计一次。

**控制修订。** [首轮控制](attempt-01/workspace/controls.jsonl)已拒绝 34 个非法输入，但其中四个层内冲突例子同时违反输出要求，无法单独验证匹配检查。第二轮增加四个门串，顺序执行时全部通过，仅把相邻门放入同一层就分别因匹配冲突被拒绝。另在带权删门结果转成整数掩码前检查逐层结构、计价及作用；[合并程序](../../code/borrowed_depth/swap/merge.py)增加小宽度组别与规模核查，对 19 行逐行删除、重复以及改目标、改查询数的 40 项修改全部拒绝。补测分别记录在[控制第 5 行](attempt-02/workspace/controls.jsonl)和[汇总第 8 行](attempt-02/workspace/summary.jsonl)。求解器代码未变。

## 原门表穷举

[前次搜索](../2026-12-18-borrowed-permutation/README.md#深度搜索)按两层矩阵保留一份实现。本次 [check.py](../../code/borrowed_depth/swap/check.py) 保留每个矩阵的全部有序分解。五层按时间记为 $A,B,C,E,D$，令 $X=BA,Y=ED$。按 $CX=YP$ 的列集合相等恢复置换 P，命中后遍历 X 和 Y 的分解笛卡尔积，不按循环类型预筛。六线按 X 的序号模 16 分片。[汇总第 1–7 行](attempt-02/workspace/summary.jsonl)的矩阵数、列集合数、23,120,921 个 $(X,C)$ 和 6,660,415 个命中三元组与先前记录吻合。对每份具体门表及其提取结果都比对完整真值表。

| N | 命中的有标号目标 | 正确原门表 `words` | 原表与输入的组合 `inputs` | 极小原表 `minimal` | 只有一种极小删法 `unique` | 最多删法 |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 1 | 1 | 1 |
| 1 | 1 | 1 | 2 | 1 | 1 | 1 |
| 2 | 2 | 81 | 324 | 21 | 71 | 3 |
| 3 | 4 | 781 | 6,248 | 61 | 751 | 3 |
| 4 | 10 | 43,441 | 695,056 | 1,321 | 38,881 | 9 |
| 5 | 26 | 997,641 | 31,924,512 | 6,201 | 921,041 | 9 |
| 6 | 76 | 57,739,441 | 3,695,324,224 | 138,301 | 51,572,791 | 27 |
| 合计 | 120 | 58,781,387 | 3,727,950,367 | 145,907 | 52,533,537 | 27 |

`inputs` 是 `words` 乘 $2^N$，同一输入同时检查原表和删门结果，表中只计一次。原始分片的 `targets` 对每个目标存 `[总门数, 极小子表数, 频数]`。对 r 对换位的每个目标，最少 $3r$ 门，达到此门数的原表恰有 $20^r$ 份。例如六线三对换位有 15 个目标，共 $15\times20^3=120,000$ 份九门表，见第 7 行 `by_gates[3][9]`。全部原表与其极小子表的有序对有 73,564,887 个。

**选择数的证据。** 对每对换位，独立穷举两线的 $3^5$ 份原表及正确子集，按实际出现的有向门查可选数；不同对的乘法使用原门表定理。五、六线没有遍历每份原表的所有全局子集。首轮之后另推得[一份原表的极小删法数为 $3^s$](../../theory/borrowed-swap.md#一份原门表有多少种极小删法)，其中 s 为五次直连的换位对数。第二轮逐份核对了这个推论；审计器另查 174 项按总门数剥去这些线对的计数等式。该推论是事后书面分析。

## 直接遍历与许可图对照

[small.py](../../code/borrowed_depth/swap/small.py) 在 0 至 4 线上另按有序端点生成匹配，直接遍历全部五时隙组合。与交会法逐项比较目标和（时隙、控制、目标）集合。共检查 9,782,677 份门表，命中 44,305 份。对成功门表的 8,632,165 个删门子集逐个查作用，397,765 个保留原作用。按门数递增独立判定包含极小性，再核对每一份的最小费用、极小子表数及返回值。单删贪心的负对照为连做两次的同一门：保持原表与全部删去都正确，两种单删均错误。

以全部正确门表为起点，按所需许可集合对所有超集累积最小费用和极小表数，与逐对综合比较。读数见 [small.jsonl](attempt-02/workspace/small.jsonl) 中的 `graph` 行。审计器另从两线三门的真值表及许可位组合重算下表。费用只累加可行项的最小值。

| 范围 | 查询数 | 可行 | 最小费用之和 | 极小表数之和 |
|---|---:|---:|---:|---:|
| 0 至 4 线全部静态无自环有向图 × 所有置换 | 98,698 | 11,127 | 21,943 | 435,226 |
| 2、3、4 线，单交换，逐时隙改变该对双向许可 | 3,072 | 2,094 | 26,598 | 7,680 |
| 四线双交换，逐时隙改变两对双向许可 | 1,048,576 | 487,204 | 11,352,970 | 6,553,600 |

时变组的其他边全开。单交换每组有 $2^{10}$ 种许可，其中 698 种可行；双交换恰有 $698^2$ 种可行。三、四线单交换与两点逐时隙诱导限制也逐项一致。没有遍历四线所有边同时独立变化的 $2^{60}$ 种许可。

**六层边界。** [控制第 2–4 行](attempt-02/workspace/controls.jsonl)按允许匹配逐层扩展全部可达真值表。双向四环交换两对对顶点、单向三角形交换 0 和 1 并固定 2，均到第六层首次命中。三角形的两点诱导图只有 $0\to1$，可达集合在一层后稳定在两个元素，不含交换。[审计器](../../code/borrowed_depth/swap/audit.py)用行掩码和边子集重算了三组可达数。

## 形式证明

四个独立目标依次为四层联合界、任意深度最小性、置换深度、原门表删门。新增部分有七个证明模块和一个测试模块。[新增公理检查](../../theory/Q1GroverTest/Swap.lean)覆盖 27 个公开定理，`visits` 不依赖公理，其余 26 项依赖 `propext, Classical.choice, Quot.sound`。四入口共 415 个不同声明有断言。计数、非负加权费用公式及 Python 对象与数学定义的对应另以书面论证或程序检验。

| 核查 | 记录 |
|---|---|
| 干净重建 | [四份输入哈希](verify-01/inputs.sha256) · [新增源码](verify-01/source.tar.gz) · [日志](verify-01/lean.log) · [退出 0](verify-01/lean.exit)。第 1–192 行为本地模块，恰与四入口导入闭包一致，第 193 行完成 1,376 项任务。 |
| 工作区 | [日志](verify-01/workspace.log) · [退出 0](verify-01/workspace.exit)。在 `apaper/theory/` 运行 `timeout 3600 lake build Q1Grover Q1GroverTest Q1GroverTest.Borrowed Q1GroverTest.Minimum Q1GroverTest.Permutation Q1GroverTest.Swap`，包括默认目标，允许增量构建，1,395 项任务。 |

## 复现

以下各段从仓库根目录开始。首段只核对记录。前文的 18 进程命令是历史记录，活动入口会拒绝该设置。

```bash
set -eu
d=apaper/result/2026-12-18-borrowed-swap
sha256sum --quiet -c "$d/SHA256SUMS"
python3 -B -m apaper.code.borrowed_depth.swap.audit
```

### 串行复核

```bash
set -euo pipefail
t=$(mktemp -d)
bash apaper/code/borrowed_depth/swap/run.sh "$t/check"
cmp "$t/check/controls.jsonl" apaper/result/2026-12-18-borrowed-swap/attempt-02/workspace/controls.jsonl
```

`run.sh` 默认只查第二轮控制。显式 `all` 才会逐项执行全量任务，每项独占受限服务、保留命令和整组资源。首轮的差异由旧快照和日志审计。现行入口的控制结果见[限额复核](../2026-12-18-borrowed-audit/limits-02/README.md)。

### 重建四组证明

历史四组入口已全部纳入[八入口受限重建](../2026-12-18-borrowed-audit/README.md#从快照重建-lean)。有限枚举用于检验实现与统计，任意宽度的下界来自形式证明。
