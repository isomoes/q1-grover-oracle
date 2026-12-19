# 门数预算下的四层 CNOT 借用线压缩

实验编号 2026-12-18-borrowed-budget；2026-12-19 执行。[运行前协议](protocol.md) · [理论说明](../../theory/borrowed-budgets.md) · [实现](../../code/borrowed_depth/budget.py) · [检查器](../../code/borrowed_depth/check_budget.py)

`budget(n,b,layers)` 接受与 `tighten` 相同的固定线号、全连接 CNOT 匹配表，借用输入任意且须严格归还。返回不可变 `Result`，沿用 `.data` 和压缩前计数 `.relays`。给定输入门数 g，目标为四层门数不增且 `.borrowed ≤ min(b,worst(n),max(0,(2*g-n)//13))`。不保证全局最优综合。

## 移门顺序

外移会产生新的中层空位。以检查器 `pair("AA","unlock")` 为例，x=(0,1)，y=(2,3)，U 伙伴为 (4,5)，V 伙伴为 (5,4)。首层数据门为 2→4、3→5、6→7，末层为 0→1、5→6。起初第一条中继无处移；第二条的 4→3 从 V 移到 R 后，第一条的 0→4 才能从 U 移到 V。若正反各扫一遍即停，可能漏掉这一步。

实现分两阶段，每条中继每阶段至多检查正反各一次，删除时撤去四门：

1. 先尝试直接并入外层或把伙伴门移到外层。外层释放的中继端点与其他中继的端点和伙伴都不同，不会给其他中继新增外移机会。
2. 再尝试跨中层。移走 U 的伙伴门时，该伙伴原先在 V 空闲，且在 U 只属于本中继，故不会解锁别的跨层移动；反向同理。反序同时交换两种中继角色。`tighten` 已用闲线展开的门保留为数据门。

残留 k 条时，数据门端点并集大小 s 至多 `2(g−4k)−5k`：中层交叠至少 k，各外层与中层并集交叠至少 2k。中继端点均在并集中。以闲数据线逐个替代后，借用数为 `max(0,k+s−n)`；正值时 `13k ≤ 2g−s`，从而 `13(k+s−n) ≤ 2g−n`。使用线号数组、常数遍扫描和一次重标，额外时间与空间均为 O(n+b)。这是结构分析，未做计时或 Lean 核验。

## 观察与结论

首次运行三轮退出码均为 0，无失败或协议变更。每个合法表均检查原作用、`tighten` 和两个新输出的全部基向量列，补恒等到原线数；另核对分层、门数、宽度、重标、剩余伙伴占用及数据支持界。

| 原始输出 | 结果 |
|---|---|
| [control](attempt-01/control.jsonl) | 9 个非法输入均拒绝；六个既有块保持宽度 1、1、2、3、4、5。`sparse=[n,g,旧宽度,新宽度,新门数]` 为 `[5,6,1,0,3]`，此时 `(12−5)//13=0`。 |
| [moves](attempt-01/moves.jsonl) | 直放、外移、跨层、新空位各 8 例，均删两条省六门。`idle` 每行是新增闲线、旧宽度、新宽度；九线块加 1 根时旧程序已替换一条，结果 2→2；加 2、3、64 根时分别为 3→1、3→0、3→0。 |
| [blocks](attempt-01/blocks.jsonl) | `equal` 每行为种子列表、填充线数、n、g、输出宽度。9 组 × 3 种填充共 27 例取整后达到上界。如 9+12 加三线两门得 n=24，g=58，`(116−24)//13=7`。另 9 例各加两根闲线，旧宽度 k 超出新界 k−1，输出 k−2。 |

据此接受协议覆盖范围内的实现。样例取等只说明算法在这些输入上的输出，未检验任意综合的最小宽度或最小门数。

## 复核

仓库根目录，Linux x86_64，Python 3.12.3 标准库，基线 `19764c33fc408c009acd6d61750d634164249dce`。未提交源码及依赖见 `attempt-01/`；同目录 `.jsonl`、`.stderr`、`.exit` 分别存 stdout、stderr、退出码。`inputs.sha256` 固定旧四个模块和已有种子输入；总清单还包含快照及输出。无随机种子，每轮 600 秒。

```bash
sha256sum -c apaper/result/2026-12-18-borrowed-budget/SHA256SUMS
timeout 600 python3 -B -m apaper.code.borrowed_depth.check_budget control
timeout 600 python3 -B -m apaper.code.borrowed_depth.check_budget moves
timeout 600 python3 -B -m apaper.code.borrowed_depth.check_budget blocks
```

独立使用快照模块和冻结种子重放，逐字节比较 stdout；[重放状态](replay.status)三项均为 0：

```bash
set -eo pipefail
d=apaper/result/2026-12-18-borrowed-budget/attempt-01
for mode in control moves blocks
do
  timeout 600 python3 -B -m apaper.result.2026-12-18-borrowed-budget.attempt-01.check_budget "$mode" | cmp - "$d/$mode.jsonl"
  echo "$mode $?"
done
```
