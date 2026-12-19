# 全连接 CNOT 借用位：证明重建与程序复现

2026-12-18 UTC 起，12 月 19 日更新。[选型决策](../../synthesis/component-choice-2026-12-18.md) · [八入口协议](joint-protocol.md) · [前两轮协议](protocol.md) · [第三轮协议](validation-protocol.md) · [校验清单](SHA256SUMS)

**结论。** 在固定线号、每层为有向匹配、对全部输入实现 $(x,y)\mapsto(Mx,y)$ 的模型中，[首次有效深度](../../theory/borrowed-normal-form.md)、[全 n 精确宽度](../../theory/borrowed-width.md)和[每一级生效的门数门槛](../../theory/borrowed-budgets.md#1-精确门槛)均通过独立构建。三轮程序重放分别有 32、51、52 份输出与原记录逐字节一致，每轮另有四项历史失败按预期复现。随后用[另一种枚举](../2026-12-18-borrowed-depth/canonical-protocol.md)再次复得五线分离矩阵 6,720 个，分为 16 类。

**版本。** 基线 `19764c33fc408c009acd6d61750d634164249dce` 加各轮保存的源码。Linux x86_64，CPython 3.12.3，振幅检查用[锁定依赖](../../code/path_cx/requirements.txt)，其余 Python 检查只用标准库。Lean 4.31.0，Mathlib v4.31.0，以[项目锁文件](../../theory/lake-manifest.json)为准。各副本在同一台机器上执行，无随机抽样。所有命令从仓库根目录开始。

## 快速核对

本次归档可以直接核对文件完整性。在仓库根目录执行：

```bash
sha256sum --quiet -c apaper/result/2026-12-18-borrowed-audit/SHA256SUMS
```

总清单在 2026-12-19 归档时生成，按仓库相对路径覆盖主线实验记录、局部清单、源码、证明、书面推导和选型记录。`-nine`、`-small`、`-spectrum` 三份原有根清单及逐矩阵实验中 `fourteen/`、`nine_data/first/`、`independent/{attempt-01,replay-01}/` 的原清单均以各自目录为根。

## 分批核验进度

2026-12-19 归档时，[第三轮](batches-join.md)的 [12 线](batches-03/full-BorrowedProfile12/exit)和 [15 线](batches-03/full-BorrowedProfile15/exit)检查均退出 0。`BorrowedPair9` 的[退出码为 125](batches-03/full-BorrowedPair9/exit)，[服务日志](batches-03/full-BorrowedPair9/systemd.log)记录 `TERM`，[资源记录](batches-03/full-BorrowedPair9/resources)只有起始读数，无法判定中断原因。这是双中继证书的重建，和[已通过的九数据线省门证书](../2026-12-18-borrowed-tradeoff/README.md#中断与分批重建)是两项检查。

三份活动源码的散列仍对应[原始版本](../../code/borrowed_depth/verification/batches.py)，与[分批版散列](batches-03/full.sha256)不同。[构建器](../../code/borrowed_depth/verification/rebuild.py)会拒绝旧版。按[分批协议](batches-protocol.md)完成核验、比对并采用分批源码后，才能继续[第二轮独立重建](joint-revision.md)。当前没有 `joint-02` 的完成记录。

**以下是完成分批切换和第二轮归档后的检查步骤。** [早期证据检查器](../../code/borrowed_depth/check_audit.py)会比较分批源码和原始证书，[投影检查器](../../code/borrowed_depth/projection/audit.py)另算给定目标的证书。[联合检查器](../../code/borrowed_depth/verification/audit.py)还需填入新归档的实际清单散列，才能核对八入口导入闭包、声明、公理查询及资源。三个命令均不执行归档程序。

```bash
set -euo pipefail
C=apaper/code/borrowed_depth
t=$(mktemp -d)
for item in check_audit projection/audit verification/audit; do
  dest="$t/${item%/*}"
  bash "$C/verification/limited.sh" "$dest" 180 512 python3 -EB "$C/$item.py"
  test ! -s "$dest/stderr"
  cat "$dest/stdout"
done
```

## 资源保护与使用次序

先读[中断与分批重建](../2026-12-18-borrowed-tradeoff/README.md#中断与分批重建)：旧八线成功后，九线没有完成记录，缺总退出码，没有足以确认主机卡死原因的 OOM 日志。早期抽样测得 `high 491` 后停止；正式证书改为 16、62 批，首次构建的进程组峰值分别为 1,091,854,336、1,436,479,488 字节。保留失败记录，**禁止重跑旧九线整份判定或旧并行探索驱动**。

[统一入口](../../code/borrowed_depth/verification/limited.sh)先检查物理内存和祖先 cgroup 的余量，预留至少一半主机内存，固定同一用户的服务名以防重叠。单次整组最多 8192 MiB，回收阈值为所给硬限的 75%，禁交换、一个 CPU 的配额、至多 128 个任务。缺少控制器、限额未生效、输出目录已存在、内存事件非零或缺失时停止。峰值取 `resources` 的 `memory.peak`，含进程和缓存，服务摘要中同名数字有时偏小。已有运行器的驱动脚本直接执行，不能再套一层同名服务。没有匹配的受限环境时，只检查现有文件。

| 证据范围 | 入口与结果 |
|---|---|
| 拒绝重叠、复用目录和不安全参数，传递非零状态 | [第一次检查](limits-01/README.md)保留诊断误判；[第二次检查](limits-02/README.md)在旧事件记录上测试停止规则，13 组均无新回收或 OOM。`bash apaper/code/borrowed_depth/verification/controls.sh NEW_DIRECTORY` 逐组执行。 |
| 最小规模、置换、原时隙删门 | [三、四线任意深度排除](../2026-12-18-borrowed-minimum/README.md)、[置换分类](../2026-12-18-borrowed-permutation/README.md)、[五时隙有向判据](../2026-12-18-borrowed-swap/README.md)。前三次扩充的构建与有限实验保留原计数。 |
| 四层直和与五层门差 | [分块器](../2026-12-18-borrowed-direct-sum/README.md)检查 393,109 份门表；[第 7 类端点下界](../2026-12-18-borrowed-penalty/README.md)有两种计数及内核检查。 |
| 同一矩阵省门和长时限下界 | [逐矩阵](../2026-12-18-borrowed-tradeoff/README.md)区分超时探索、完整固定目标枚举和形式化排除；[投影与隔离](../2026-12-18-borrowed-projection/README.md)分别记录程序对照和全称定理。 |

## Lean 证据

### 八个入口

按[协议](joint-protocol.md)固定[源码](joint-01/source.tar.gz)和[清单](joint-01/inputs.sha256)，从 [249 个本地模块的拓扑顺序](joint-01/plan.json)复核 `Q1GroverTest.{Borrowed,Minimum,Permutation,Swap,DirectSum,Penalty,Tradeoff,Projection}`。[工作区七步](joint-01/workspace.jsonl)包括两个测试入口、一次八入口联合构建和四次公理查询；联合构建第 3 行报告 1,437 项任务，其中包括外部依赖及缓存命中。不得把这个数当作新编的本地模块数。

**第一轮独立构建未完成。** [逐步原文](joint-01/clean.jsonl)中第 1–79 项成功，最高 `memory.peak` 为 1,765,625,856 字节（`BorrowedProfile6`）。第 80 项 `BorrowedProfile12` 达到一小时墙钟上限，[服务诊断](joint-01/clean.stderr)是 `timeout`、`TERM`，[驱动退出 1](joint-01/clean.exit)，后续步骤没有启动。该步只有开始读数；服务摘要中的峰值 3.5G 不能代替缺失的 `memory.events` 与 `memory.peak`。没有据此判定 OOM 或证明错误。旧源码仅供审查，不再运行。后续按[分段协议](batches-protocol.md)重做检查。

681 个不同声明分别依赖 `[propext, Classical.choice, Quot.sound]` 588 项、`[propext, Quot.sound]` 20 项、`[propext]` 55 项、不依赖公理 18 项。后四组新查询依次为 81、67、91、27 项。检查器逐项核对 `#guard_msgs`，另查导入闭包、重复名字、禁用标识和九个锁定依赖。此数统计指定声明。核心新结论与具体假设见[证明索引](../../theory/README.md#all-to-all-cnot)。

### 首轮单入口构建（保留原记录）

| 检查 | 结果与定位 |
|---|---|
| 独立构建 | [源码与三份配置](lean-source.tar.gz)，[日志](lean-01.log)，[退出 0](lean-01.exit)。从空的项目 `.lake/build` 开始，仅复用锁定的 `.lake/packages`。总计 840 项任务，日志第 1–154 行逐项列出新编译的 154 个本地模块，第 155 行完成。 |
| 导入覆盖 | 从 [Q1GroverTest.Borrowed](../../theory/Q1GroverTest/Borrowed.lean) 递归追踪本地导入，恰与 `Q1Grover*/Borrowed*.lean` 文件集合及重建列表相同。默认导入另覆盖基础和单向链。 |
| 公理断言 | `#guard_msgs` 校验 297 个不同声明的 `#print axioms` 输出。295 项在测试模块，2 项在 [BorrowedExample](../../theory/Q1Grover/BorrowedExample.lean)。其中 274 项依赖 `propext, Classical.choice, Quot.sound`，7 项依赖 `propext, Quot.sound`，10 项只依赖 `propext`，6 项不依赖公理。另扫描 154 个文件，没有 `sorry`、`admit`、`axiom`、`native_decide` 标识。 |
| 工作区联合构建 | 在 `apaper/theory/` 运行 `timeout 3600 lake build Q1Grover Q1GroverTest Q1GroverTest.Borrowed`，[退出 0](workspace-01.exit)，[924 项任务](workspace-01.log)。这次允许复用项目缓存，目标范围也更大。 |

工作区首次合并审计时，[旧断言](cap-guard-first.tar.gz)把 `capWidth_le` 的依赖多写了 `Classical.choice`，[日志第 12–20 行](cap-guard-first.log)显示实际仅为 `propext, Quot.sound`，构建失败。修正该行后[增量构建](cap-guard-02.log)和独立构建均通过。两个 157 文件快照逐字节比较，只有这一行不同。另有[九线双中继证书的首次类型错误及修订](../2026-12-18-borrowed-pair/README.md#最终证书与精确第二级)。

**核验范围。** [借用位接口](../../theory/Q1Grover/BorrowedAmbient.lean)量化全部布尔输入。由于门集只含无相位的置换，线性延拓给出带参考系的相干作用。`cap_family`、`cap_step`、`cap_universal`、`cap_jump` 的[完整声明](../../theory/Q1Grover/BorrowedCap.lean)不含待补的搜索或证书假设。生成器只提供有限数据和证明文本，内核检查其覆盖性。所有五线分类统计、[16 类混排与门表数](../../theory/borrowed-direct-sum.md)、[长循环推广](../../theory/borrowed-cycles.md)和 Python 实现另有程序或书面依据，不用作联合门槛的前提。

### 从快照重建 Lean

`joint-01` 仅保留历史结果。下列步骤只用于重新冻结的安全分批版本，须先核对相应归档和清单。

```bash
set -euo pipefail
root=$PWD
a=apaper/result/2026-12-18-borrowed-audit/joint-02
v=apaper/code/borrowed_depth/verification
test -d apaper/theory/.lake/packages
sha256sum --quiet -c "$a/inputs.sha256"
t=$(mktemp -d)
tar -xzf "$a/source.tar.gz" -C "$t"
mkdir -p "$t/apaper/theory/.lake"
ln -s "$root/apaper/theory/.lake/packages" "$t/apaper/theory/.lake/packages"
(
  cd "$t"
  tail -n +4 "$root/$a/inputs.sha256" | sha256sum --quiet -c -
  test ! -e apaper/theory/.lake/build
  python3 -EB "$v/rebuild.py" plan > plan.json
  cmp plan.json "$root/$a/plan.json"
  python3 -EB "$v/rebuild.py" clean "$t/run"
  test "$(wc -l < "$t/run/steps.jsonl")" = 254
  tail -n +4 "$root/$a/inputs.sha256" | sha256sum --quiet -c -
)
sha256sum --quiet -c "$a/inputs.sha256"
```

清单前三项是压缩包、计划和文件索引；其余 257 项逐一检查包内文件。只链接锁定的依赖缓存和共享工具链。若尚未安装，先见[依赖准备](../../theory/README.md#build)。`clean` 逐模块调用受限服务，通常 4096 MiB，两份分批证书各 6144 MiB，四份历史耗时较长的模块各 8192 MiB，公理查询各 2048 MiB；总时限三小时。任何一步失败即停，保留 `$t/run/`。独立计算不要求服务编号、耗时或峰值相同。

## 程序重放

| 轮次 | 快照及日志 | 正常输出 | 生成的 Lean 文件（含在正常输出内） | 逐项证据 |
|---|---|---:|---:|---|
| 01 | [源码](replay-source.tar.gz) · [日志](replay-01.log) | 32 | 5 | [状态和 stderr](replay-01-status.tar.gz) · [输出哈希](replay-01-output.sha256) |
| 02 | [源码](replay-02-source.tar.gz) · [日志](replay-02.log) · [退出 0](replay-02.exit) | 51 | 7 | [状态和 stderr](replay-02-status.tar.gz) · [输出哈希](replay-02-output.sha256) |
| 03 | [源码](replay-03-source.tar.gz) · [日志](replay-03.log) · [退出 0](replay-03.exit) | 52 | 7 | [状态和 stderr](replay-03-status.tar.gz) · [输出哈希](replay-03-output.sha256) |

计数按日志中的 `identical` 行。首轮未单存总退出码，保有末行 `completed` 和所有子命令状态。三轮各项正常任务均退出 0 且 stderr 为空。后轮包含前轮的全部输出；两次直接比较共同文件，分别有 32、51 份逐字节相同。第三轮新增 `cap-containers.jsonl`。输出哈希清单在三轮结束后从各自独立输出目录生成，以该目录为根；原始结果保留在各实验目录。第三轮的状态包包含 $52\times2+4=108$ 个文件。

重放时，原记录供 `cmp` 对照。程序间传递的 `census.jsonl`、各块的输入、双中继搜索输出等取当轮重新生成的数据。四次九线双中继探索按当时各自的源码重建。生成的文件包括 `BorrowedProfile{5,6,8,12,15}.lean` 和 `BorrowedPair{8,9}.lean`；另两份九线 `Profile` 由手填有限数据和 Lean 核验完成。

| 结果 | 原始证据 |
|---|---|
| 五线分类、门数、相位 | [全量枚举及 Bell 检查](../2026-12-18-borrowed-depth/README.md)。`census.jsonl` 第 21 行给出 6,720，第 39 行给出 16 类及门数分布；`coherent.jsonl` 第 20 行给出 36 次检查的最大误差 `8.326672684688674e-17`，门槛为 `1e-12`。 |
| 宽度下界与例外 | [五线投影](../2026-12-18-borrowed-blocks/README.md)、[六线与九线](../2026-12-18-borrowed-width/README.md)、[独立九线枚举](../2026-12-18-borrowed-nine/README.md)、[首尾匹配收缩](../2026-12-18-borrowed-certificate/README.md)、[六八线](../2026-12-18-borrowed-small/README.md)、[十二十五线](../2026-12-18-borrowed-larger/README.md)、[统一证书](../2026-12-18-borrowed-profile/README.md)。 |
| 每级取等 | [早期九线两根构造](../2026-12-18-borrowed-spectrum/README.md)、[稀疏门表](../2026-12-18-borrowed-sparse/README.md)、[八线与九线的 19 门证书](../2026-12-18-borrowed-pair/README.md#最终证书与精确第二级)。 |
| 已给门表的改写 | [正规形](../2026-12-18-borrowed-rewrite/README.md)、[精确宽度](../2026-12-18-borrowed-tighten/README.md)、[重叠计数](../2026-12-18-borrowed-budget/README.md)、[固定门数的完整界](../2026-12-18-borrowed-cap/README.md)。最后一项也记录了程序保留两根、实际可再减线的两个矩阵。 |

**单独的五线复算。** 三轮重放之后，[完整真值表法](../2026-12-18-borrowed-depth/README.md#从必要结构复算五线分类和门表数)分别对原输入和第三轮重建的输入运行。两次 274 行输出相同。256 型中 30 型分离，恢复标号和时间方向后得到 7,200 份四层门表。这个追加核查单独计数，没有并入上表的 52 份输出。

### 历史失败和边界对照

每轮重放另有以下四项退出 1。第三轮[原始合并日志](replay-03-failures.tar.gz)单独保留。

| 失败 | 复核条件和处理 |
|---|---|
| [五层后缀](../2026-12-18-borrowed-depth/census-attempt1.log) | 输入 1 得到 12，期望 10。取消多余的后缀反排，增加反排负对照。 |
| [十二线旧构造](../2026-12-18-borrowed-larger/twelve.jsonl) | 有三对外层匹配，唯一性断言失败。[后续检查](../2026-12-18-borrowed-larger/shift.jsonl)找到了真实的零借用解，最终使用不同矩阵。 |
| [九线旧版筛选](../2026-12-18-borrowed-spectrum/README.md#运行日志) | 复得原 JSONL 前缀与 `KeyError: 2`。增加对缺失伙伴门的检测。 |
| [移门顺序](../2026-12-18-borrowed-tighten/attempt-01/six.stderr) | `ValueError: layer is not a matching`。保留控制项通过、六线失败的记录，修订后重跑。 |

除九线筛选按前缀和末行核对外，其余三项归一化栈中源码绝对路径前缀，再比较全部非空日志。[首次 revisit](../2026-12-18-borrowed-pair/revisit.jsonl)另有 600 秒超时，退出 124。重放保留它的六行，与修订版第 1、3–7 行比较，未要求再次触发超时。

第三轮前增加两种失败对照：

- [容器校验](../2026-12-18-borrowed-cap/README.md#容器检查的失败对照)：自定义元类可重载相等比较。改用类型同一性判断后，六个非法示例均被拒绝，八种普通列表或元组的组合均通过。
- [日志校验](../../code/borrowed_depth/check_traces.sh)：按等价、末行不同、同时为空、同时缺失、单方缺失的顺序，[修订前](trace-before.log)退出码为 `0,1,0,0,1`，[修订后](trace-after.log)为 `0,1,1,2,2`。逐项输入与诊断在[对照归档](trace-controls.tar.gz)。[修订前源码](validation-before-source.tar.gz)保留供复核。

```bash
set -eu
s=apaper/code/borrowed_depth
a=apaper/result/2026-12-18-borrowed-audit
t=$(mktemp -d)
tar -xzf "$a/replay-02-source.tar.gz" -C "$t" "$s/reproduce.sh"
status=0
bash "$s/check_traces.sh" "$t/$s/reproduce.sh" "$t/old" > "$t/old.log" || status=$?
test "$status" = 1
cmp "$a/trace-before.log" "$t/old.log"
bash "$s/check_traces.sh" "$s/reproduce.sh" "$t/new" > "$t/new.log"
cmp "$a/trace-after.log" "$t/new.log"
```

### 从快照重放最终版本

下面的 `artifacts` 必须事先不存在。各子命令的时限由[重放脚本](../../code/borrowed_depth/reproduce.sh)设置，失败时保留输出。依赖和机器不同可能影响振幅误差的末位；本机采用严格字节比较，跨环境判断振幅正确性时另按[原协议](../2026-12-18-borrowed-depth/README.md#追加协议带参考系的振幅核验2026-12-18枚举后)检查。

```bash
set -euo pipefail
a=$PWD/apaper/result/2026-12-18-borrowed-audit
t=$(mktemp -d)
git archive 19764c33fc408c009acd6d61750d634164249dce apaper | tar -xC "$t"
cp -R apaper/result/2026-12-18-borrowed-* "$t/apaper/result/"
tar -xzf "$a/replay-03-source.tar.gz" -C "$t"
tar -xzf "$a/../2026-12-18-borrowed-depth/canonical-01/source.tar.gz" -C "$t"
(
  cd "$t"
  unset PYTHONPATH PYTHONOPTIMIZE
  uv venv --python 3.12.3 env
  uv pip sync --python env/bin/python apaper/code/path_cx/requirements.txt
  s=apaper/code/borrowed_depth
  guard="$a/../../code/borrowed_depth/verification/limited.sh"
  bash "$guard" "$t/replay" 10800 4096 env "BELL_PYTHON=$PWD/env/bin/python" \
    bash "$s/reproduce.sh" artifacts
  test ! -s replay/stderr
  cmp "$a/replay-03.log" replay/stdout
  bash "$guard" "$t/five" 180 512 python3 -EB "$s/check_five.py" \
    artifacts/census.jsonl artifacts/blocks.jsonl artifacts/dual.jsonl
  test ! -s five/stderr
  cmp "$a/../2026-12-18-borrowed-depth/canonical-01/tables.jsonl" five/stdout
  cd artifacts
  sha256sum --quiet -c "$a"/replay-0?-output.sha256
)
```

可复现性限于上述契约、输入和版本。独立重放可以检出归档和实现偏差；它不能单独证明枚举的数学覆盖性、任意矩阵的综合最优性、文献优先权或硬件加速。
