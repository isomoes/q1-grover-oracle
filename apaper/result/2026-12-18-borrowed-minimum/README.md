# 任意深度下最少需要几根数据线？

2026-12-18 UTC。[首篇选型](../../synthesis/component-choice-2026-12-18.md) · [数学证明](../../theory/borrowed-minimum.md) · [追加审计协议](verification-protocol.md) · [校验清单](SHA256SUMS)

**结论。** 固定线号、全连接、纯 CNOT 匹配层。任意 $n\le4$ 的目标，即使借用任意多根逐点归还的线，也不能缩短最少深度。$n\ge5$ 时每个规模都有可从 5 层降至 4 层的例子，只需借一根。[Lean 主定理](../../theory/Q1Grover/Minimum/Separation.lean)量化可选的共同期限 d。程序用于找出必须排除的情况、选择证明条件并交叉核对数据；没有给借用线数设置一个经验截断。

**版本。** Linux x86_64、CPython 3.12.3 标准库、Lean 4.31.0、Mathlib v4.31.0，沿用[锁文件](../../theory/lake-manifest.json)。基线 `19764c33fc408c009acd6d61750d634164249dce` 加下列快照。确定性精确比较。此处是[原四层总审计](../2026-12-18-borrowed-audit/README.md)之后的追加核查，六份输出单独计数。

## 过程与原始数据

每一步在测量前单独写协议。各目录都有 `source.tar.gz`、`inputs.sha256`、`rows.jsonl`、`stderr` 和 `exit`，五次退出码均为 0，标准错误为空。时限为每次命令的秒数；完整原命令见协议。

| 步骤 | 协议、入口和时限 | 原始输出 | 控制和作用 |
|---|---|---|---|
| 1 | [无借用目录](protocol.md) · [catalog.py](../../code/borrowed_depth/minimum/catalog.py) · 120 | [13 行](catalog-01/rows.jsonl) | 逐层生成，按整数输入重放每份见证。核对匹配数、可逆矩阵总数、距离、对称像与[原四层记录](../2026-12-18-borrowed-depth/census.jsonl)。 |
| 2 | [两侧投影](projection-protocol.md) · [projection.py](../../code/borrowed_depth/minimum/projection.py) · 300 | [9 行](projection-01/rows.jsonl) | 7 项控制通过。每侧 5,937 种外层、次外层和路径选择；四线 8 类均不通过中心匹配检查。 |
| 3 | [独立复算](independent-protocol.md) · [independent.py](../../code/borrowed_depth/minimum/independent.py) · 300 | [13 行](independent-01/rows.jsonl) | 按输入真值表、独立列空间和 2+3 层交会复算；按位集相交重建两侧候选。普通五层和有中继的正对照均保留。 |
| 4 | [压缩条件](filter-protocol.md) · [filters.py](../../code/borrowed_depth/minimum/filters.py) · 180 | [8 行](filter-01/rows.jsonl) | 5,937 种选择压为 5,649 个不同编码。每种编码对应用三种外线行值集合、两种内部伙伴要求，六列均排除全部目标。 |
| 5 | [逐位置枚举](local-protocol.md) · [local.py](../../code/borrowed_depth/minimum/local.py) · 240 | [9 行](local-01/rows.jsonl) | 从外层匹配对开始，不依赖已生成的两层路径表。恒等、交换与普通五层均保留。三循环也直接核验。最终条件用于内核证明。 |

### 无借用深度

下表是[第 3 步第 1–4 行](independent-01/rows.jsonl)的 `reachable`，也是第 1 步 `new_maps` 的前缀和；用空层补足截止深度。例外指无法在五层内实现的矩阵。按同时重标、求逆、转置合并对称像。

| n | ≤0 | ≤1 | ≤2 | ≤3 | ≤4 | ≤5 | ≤6 | 例外数 | 例外类数 |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 1 | 1 | 1 | 1 | 1 | 1 | 0 | 0 |
| 2 | 1 | 3 | 5 | 6 | 6 | 6 | 6 | 0 | 0 |
| 3 | 1 | 7 | 31 | 82 | 142 | 166 | 168 | 2 | 1 |
| 4 | 1 | 25 | 391 | 3,363 | 13,134 | 19,926 | 20,160 | 234 | 8 |

例如四线第 5 层新增 6,792 个，第 6 层新增 $20,160-19,926=234$ 个。八个代表的大小之和为 $8+48+16+6+48+48+48+12=234$。[原始六层门表](catalog-01/rows.jsonl)第 4、6–13 行与 [Lean 的 `exceptions`](../../theory/Q1Grover/Minimum/Model.lean) 一一对应。$n=0$ 的唯一目标由覆盖证明直接处理。

### 在哪一步排除五层

前两列来自第 2、3 步：`unchanged` 表示每个数据位置都有一行保持不变，`supported` 加上中心匹配与外线支持要求。后四列来自第 5 步的**另一套枚举**：先通过逐位置局部检查，`distinct`、`wide` 分别单独加起点互异、行值支持条件，`both` 同时加。两列单项计数没有包含关系。编号见[代表表](../../theory/borrowed-minimum.md#数据线覆盖)。

| 目标 | `unchanged` | `supported` | 完整位置选择 `prefixes[-1]` | `distinct` | `wide` | `both` |
|---|---:|---:|---:|---:|---:|---:|
| 三循环 | 未单测 | 未单测 | 70 | 16 | 0 | 0 |
| 四线 1 | 1,918 | 0 | 3,268 | 112 | 0 | 0 |
| 四线 2 | 828 | 0 | 1,129 | 10 | 0 | 0 |
| 四线 3 | 485 | 0 | 188 | 2 | 0 | 0 |
| 四线 4 | 144 | 0 | 272 | 32 | 32 | 0 |
| 四线 5 | 200 | 0 | 54 | 4 | 6 | 0 |
| 四线 6 | 266 | 0 | 270 | 5 | 0 | 0 |
| 四线 7 | 410 | 0 | 188 | 4 | 0 | 0 |
| 四线 8 | 228 | 0 | 272 | 36 | 36 | 0 |

三循环加一根恒等数据线就落入四线第 1 类，所以第 2、3 步仅对四线代表做投影。第 3 步的 `local` 和 `joint` 分别允许各位置单独选择可行伙伴、要求内部伙伴组成匹配。每组四项依次为不放宽、复用起点、复用终点、两者都复用。允许复用起点后八类都还留有候选，只复用终点仍全为零。第 5 步用更宽的逐位置选择，确认四线第 4、5、8 类还须同时检查强制路径起点互异。这里的非零数均不能当作实际电路。

独立复查时发现，`independent.py` 和 `local.py` 读取给定代表，单独运行时没有都要求九项齐全且互异。[只读审计器](../../code/borrowed_depth/minimum/audit.py)补查了这项输入约束、每一阶段代表的顺序、对应门表、行与对偶行的配对，以及覆盖结果和公理断言。形式化的完备性来自位集全覆盖和真实门表必通过逐位置检查的证明。

## 复算与构建

| 检验 | 结果 |
|---|---|
| [追加源码快照](verify-01/source.tar.gz) · [输入清单](verify-01/inputs.sha256) | 22 个证明模块、1 个测试模块、五步程序、覆盖生成器、脚本和追加协议。原四层证明从[原快照](../2026-12-18-borrowed-audit/lean-source.tar.gz)恢复。 |
| [程序日志](verify-01/replay.log) · [退出 0](verify-01/replay.exit) · [逐项数据](verify-01/replay/) | 五份 JSONL 与 `CoverData.lean` 六份均逐字节相同。脚本各步读取本轮重算的前序数据。 |
| [独立构建日志](verify-01/lean.log) · [退出 0](verify-01/lean.exit) | 空项目缓存，863 项任务。新旧两个目标的导入闭包与实际编译的 177 个本地模块一致，其中 154 个为原四层模块。 |
| [工作区日志](verify-01/workspace.log) · [退出 0](verify-01/workspace.exit) | 允许增量构建，另含默认目标，947 项任务。 |
| [公理断言](../../theory/Q1GroverTest/Minimum.lean) | 新增 66 个公开定理，42 项依赖 `propext, Classical.choice, Quot.sound`，12 项依赖 `propext, Quot.sound`，9 项只依赖 `propext`，3 项不依赖公理。 |

以下命令都从仓库根目录开始。局部清单同时覆盖此目录与相应源码。首段只读记录，不执行归档中的程序。

```bash
set -eu
d=apaper/result/2026-12-18-borrowed-minimum
sha256sum --quiet -c "$d/SHA256SUMS"
python3 -B -m apaper.code.borrowed_depth.minimum.audit
```

### 从快照重放六份输出

```bash
set -euo pipefail
d=apaper/result/2026-12-18-borrowed-minimum
v=$d/verify-01
guard=$PWD/apaper/code/borrowed_depth/verification/limited.sh
sha256sum --quiet -c "$v/inputs.sha256"
t=$(mktemp -d)
cp --parents apaper/result/2026-12-18-borrowed-depth/census.jsonl "$d"/*-01/rows.jsonl "$t"
tar -xzf "$v/source.tar.gz" -C "$t"
(
  cd "$t"
  bash "$guard" "$t/limits" 3600 2048 bash apaper/code/borrowed_depth/minimum/replay.sh recomputed
)
diff -r "$v/replay" "$t/recomputed"
```

### 从空项目缓存重建两组证明

保留两入口的[历史输入清单](verify-01/inputs.sha256)。现行[受限重建](../2026-12-18-borrowed-audit/README.md#从快照重建-lean)依次覆盖 `Q1GroverTest.Borrowed`、`Q1GroverTest.Minimum` 和后续六个入口，不同时编译多个本地模块。任意宽度的[线路置换分类](../2026-12-18-borrowed-permutation/README.md)有独立记录。
