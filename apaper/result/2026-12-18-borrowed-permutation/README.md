# 只重排线路时能否借线省层？

2026-12-18 UTC。[选型](../../synthesis/component-choice-2026-12-18.md) · [深度证明](../../theory/borrowed-permutation.md) · [原协议](protocol.md) · [补充控制](control-protocol.md) · [校验清单](SHA256SUMS)

**结论。** 固定输入、输出线号，任意两根线可连 CNOT，每层为有向匹配。恒等置换最少 0 层，非恒等对合最少 3 层，有长度至少为三的循环时最少 6 层。给任意多根初值未知且逐点归还的借用线，答案不变。这排除了一个直观猜想：增加并行位置后，四循环的九个 CNOT 或许能排入五层。[一般下界](../../theory/Q1Grover/Permutation/Depth.lean)覆盖任何宽度。下面的穷举检验小规模的深度分类，逐门模拟另查综合器和计数口径。

**版本。** Linux x86_64、CPython 3.12.3 标准库、Lean 4.31.0、Mathlib v4.31.0，沿用[锁文件](../../theory/lake-manifest.json)。基线 `19764c33fc408c009acd6d61750d634164249dce` 叠加保存的源码。所有计算确定性执行，无种子。每次运行 `timeout 300 python3 -B apaper/code/borrowed_depth/permutation/check.py`，工作目录分别为仓库根和快照解包后的根目录。两轮都从头执行。

## 运行和控制

| 轮次 | 源码、输入哈希 | 工作区 | 独立副本 | 结论 |
|---|---|---|---|---|
| 01 | [快照](attempt-01/source.tar.gz) · [哈希](attempt-01/inputs.sha256) | [22 行](attempt-01/rows.jsonl) · [退出 0](attempt-01/exit) · [stderr](attempt-01/stderr) | [22 行](attempt-01/replay.jsonl) · [退出 0](attempt-01/replay.exit) · [stderr](attempt-01/replay.stderr) | 两份相同。控制项记录不全，未命中门串未必测完八个输入。 |
| 02 | [快照](attempt-02/source.tar.gz) · [哈希](attempt-02/inputs.sha256) | [23 行](attempt-02/rows.jsonl) · [退出 0](attempt-02/exit) · [stderr](attempt-02/stderr) | [23 行](attempt-02/replay.jsonl) · [退出 0](attempt-02/replay.exit) · [stderr](attempt-02/replay.stderr) | 两份相同；第 2–23 行与首轮逐字节相同。 |

四份 stderr 均为空。首轮用 `all` 比较三线门串，首次不符就停止。它足以决定是否命中，但未满足原协议的逐输入要求。看过结果后写了[补充协议](control-protocol.md)，只调整 [check.py](../../code/borrowed_depth/permutation/check.py) 的控制段，保留原记录。下列行号按**第 02 轮**。

1. 第 1 行：空表、三线恒等和交换分别为 0、0、3 层；拒绝六个非法置换输入、四种非法匹配。三线上有六个可能的有向门，0 至 6 门共 $\sum_{j=0}^6 6^j=55,987$ 份门串，每份测八个输入，共 447,896 次。
2. 第 2 行：以输出取输入的约定，`p=[1,2,0]` 只有六门时命中，90 份，按三种循环重标得到 30 类。对照 [Liu 等 v1 定理 7](https://arxiv.org/html/2406.01350v1#Thmdefinition7)，无额外线和单比特门。这里复算计数，未执行作者程序。
3. 第 3 行：同一目标采用[四层零态构造](../../theory/borrowed-permutation.md#1-答案与先例)，八个合法零态输入全部通过。改作严格借用，64 个联合输入有 48 个不符，最小的出错输入是 8，期望 8，实际 21。线 0 是最低位。借用三位只有全相等时不影响结果，因此通过数为 $2\times 8=16$。这是初态约束不同的对照。

## 深度搜索

设总线数为 N，p 把输出位置 i 映到输入位置 $p(i)$，$P$ 为其矩阵。对五层内电路补空层，把前两层的矩阵记为 X，中间层为 C，末两层的逆为 Y。枚举 $CX=YP$：将所有两层矩阵按无序列集合分组，保留组内的每个有序矩阵。若 $CX$ 与 Y 的列集合相同，Y 的第 i 列在 $CX$ 的唯一位置就是 $p(i)$。列互异来自可逆性。每个匹配自逆，故按逆序接上 Y 的两层即得到见证。每个两层矩阵只需留一份最短见证。没有预先排除任何循环类型。

| N | 匹配 | 两层内矩阵 | 列集合 | $(X,C)$ 数 | $(X,C,Y)$ 命中数 | 深度 0 / 3 / 6 |
|---:|---:|---:|---:|---:|---:|---:|
| 0 | 1 | 1 | 1 | 1 | 1 | 1 / 0 / 0 |
| 1 | 1 | 1 | 1 | 1 | 1 | 1 / 0 / 0 |
| 2 | 3 | 5 | 3 | 15 | 25 | 1 / 1 / 0 |
| 3 | 7 | 31 | 25 | 217 | 259 | 1 / 3 / 2 |
| 4 | 25 | 391 | 343 | 9,775 | 8,587 | 1 / 9 / 14 |
| 5 | 81 | 4,211 | 3,651 | 341,091 | 163,831 | 1 / 25 / 94 |
| 6 | 331 | 68,791 | 57,841 | 22,769,821 | 6,487,711 | 1 / 75 / 644 |

[第 4–10 行](attempt-02/rows.jsonl)按 N 汇总。例如第 10 行 `tested` 为 $331\times68,791$，`joined` 是对应三元组数量；同一对 $(X,C)$ 可以匹配多个 Y。总计检查 23,120,921 对，得到 6,660,415 个三元组。874 个有标号置换中，0、3、6 层分别有 7、113、754 个，其他深度均为零。短电路的最少层数来自搜索；未命中的每个目标都另有经逐输入检验的六层电路。

`by_data[n]` 固定末尾 $N-n$ 个位置，验证所有前 n 位的置换。合计 $\sum_{N=0}^6\sum_{n=0}^N n!=1,079$ 项，含无借用和空寄存器，同一总置换可出现在不同拆分中。[审计器](../../code/borrowed_depth/permutation/audit.py)以互不相交的换位计数复核每一行，另将两层矩阵数与[四层研究的原始目录](../2026-12-18-borrowed-depth/census.jsonl)核对。

## 构造与形式证明

[第 11–23 行](attempt-02/rows.jsonl)是[综合器](../../code/borrowed_depth/permutation/schedule.py)的独立检查。0 至 8 线共有 46,234 个有标号置换；9 至 12 线按循环长度的整数分拆分别取 30、42、56、77 个代表。共 46,439 份门表，每份检查全部 $2^n$ 个输入，共 11,505,851 次。全部与目标、深度分类及 $3(n-c)$ 门相符，c 为包含固定点的循环数。`example` 和 `word` 保存每一规模的整循环例子。程序用无向连通分量数独立计算 c；审计器用行掩码重算这些例子的作用。

两轮反射来自 [P68](https://arxiv.org/html/quant-ph/9804034v2#S1) 的构造，门数下界引用 [P72 定理 5.6](https://arxiv.org/pdf/2408.07898v1#page=9)。七线以上只检验构造，未搜索全部短门表。深度下界由 `five_involutive` 和 `two_identity` 独立证明；[exact_depth、stable](../../theory/Q1Grover/Permutation/Depth.lean)量化全部有限规模和借用数。形式证明不依赖这次实验或 P72 的门数下界。

| 项目 | 证据 |
|---|---|
| 联合干净构建 | [日志](attempt-01/lean.log) · [退出 0](attempt-01/lean.exit)。第 1–184 行列出的本地模块恰为三入口导入闭包，第 185 行完成 1,368 项任务。只复用 `.lake/packages`。 |
| 工作区联合构建 | [日志](attempt-01/workspace.log) · [退出 0](attempt-01/workspace.exit)。在 `apaper/theory/` 中运行 `timeout 3600 lake build Q1Grover Q1GroverTest Q1GroverTest.Borrowed Q1GroverTest.Minimum Q1GroverTest.Permutation`，允许增量构建，1,387 项任务。 |
| [新增公理检查](../../theory/Q1GroverTest/Permutation.lean) | 六个证明模块和一个测试模块。25 个公开定理均有断言，21 项用 `propext, Classical.choice, Quot.sound`，4 项无公理。三入口共 388 个不同声明。 |

## 复现

以下各段从仓库根目录开始。第一段只读检查，保留[原始四层](../2026-12-18-borrowed-audit/README.md)和[最小规模](../2026-12-18-borrowed-minimum/README.md)各自的审计范围。

```bash
set -eu
d=apaper/result/2026-12-18-borrowed-permutation
sha256sum --quiet -c "$d/SHA256SUMS"
python3 -B -m apaper.code.borrowed_depth.permutation.audit
```

### 重算两轮输出

```bash
set -euo pipefail
unset PYTHONPATH PYTHONOPTIMIZE
d=$PWD/apaper/result/2026-12-18-borrowed-permutation
guard=$PWD/apaper/code/borrowed_depth/verification/limited.sh
for attempt in "$d"/attempt-0{1,2}; do
  sha256sum --quiet -c "$attempt/inputs.sha256"
  t=$(mktemp -d)
  tar -xzf "$attempt/source.tar.gz" -C "$t"
  (
    cd "$t"
    bash "$guard" "$t/log" 300 2048 python3 -EB apaper/code/borrowed_depth/permutation/check.py
    test ! -s log/stderr
    cmp "$attempt/rows.jsonl" log/stdout
    cmp "$attempt/replay.jsonl" log/stdout
  )
done
tail -n +2 "$d/attempt-02/rows.jsonl" | cmp "$d/attempt-01/rows.jsonl" -
```

### 重建三组证明

历史三组目标 `Q1GroverTest.Borrowed`、`Q1GroverTest.Minimum`、`Q1GroverTest.Permutation` 已纳入[受限重建](../2026-12-18-borrowed-audit/README.md#从快照重建-lean)，请使用该入口。

首次获取第三方缓存的时间另计。第二轮只修改程序的控制项，未更改证明。计数和证明限于所列门集、匹配定义和借用合同；允许另配初态、免费改输出位置或加入其他门时需另作比较。
