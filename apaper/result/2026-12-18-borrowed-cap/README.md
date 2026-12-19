# 固定门数的四层借用位转换器：实现核查

2026-12-18 UTC。[首轮协议](protocol.md) · [追加协议](additional-protocol.md) · [容器检查协议](validation-protocol.md) · [数学证明](../../theory/borrowed-budgets.md) · [入口](../../code/borrowed_depth/cap.py) · [局部改写](../../code/borrowed_depth/local_moves.py) · [独立检查器](../../code/borrowed_depth/check_cap.py)

**问题。** 对一份已知正确的四层 CNOT 门表，输入有 n 根数据线、b 根借用线、g 个门，目标是保持数据变换和所有借用初值、四层门数不增，借用数至多为 $\min\{b,W(n,g)\}$。同时核对 `first_cost`、`cap_width` 与 `witness`。对照用[前一版 budget](../2026-12-18-borrowed-budget/README.md)。合法性按完整寄存器的矩阵列逐一重算，删去的借用线补恒等；门数按门表中每层长度相加。

## 结果

[首轮源码](attempt-01-source.tar.gz)的四项均在首次执行通过。静态复核发现自定义列表子类可能使 `len` 与迭代不符。按追加协议，对外的 `compress` 只接受内置列表、元组；在[第二轮源码](attempt-02-source.tar.gz)中重跑全部四项并加测 `boundary`。进一步复核发现类型相等比较可能被重载，见下方的[失败对照](#容器检查的失败对照)。[第三轮源码](attempt-03-source.tar.gz)改为检查类型的对象同一性，增加 `containers`。三轮正式运行的 4、5、6 项均退出 0，所有 stderr 为空，相邻两轮的共同输出逐字节一致。各轮目录保留 `.jsonl`、`.stderr`、`.exit`。

| 最终轮记录 | 检查内容与直接读数 |
|---|---|
| [control](attempt-03/control.jsonl) | 15 个非法输入拒绝，空表和两份短表通过。种子 `(n,k,g)` 是 `(5,1,12),(6,1,12),(8,2,19),(9,2,19),(9,3,24),(12,4,32),(15,5,40)`。十线 19 门从两根降到一根、17 门。 |
| [containers](attempt-03/containers.jsonl) | 门表、单层、单门各取列表或元组的 8 种组合均通过，6 项自定义元类对照均被 `ValueError` 拒绝。 |
| [family](attempt-03/family.jsonl) | 逐 n 列出各正级首次门数。末行：n=0…128，8,385 个门槛、25,155 个统一宽度、2,665 份实际门表通过，另有 9 份 $k=256,257,258$ 的大表。对照为七份固定种子与两种补块的整数动态规划。 |
| [sparse](attempt-03/sparse.jsonl) | 八线 256+1,152 份输入各取四种方向，共 5,632 次。单根组全部消到零，双根组均降到一根。原搜索首解超预算的 27 份单根输入也能在 12 门以内完成。 |
| [contacts](attempt-03/contacts.jsonl) | 封闭六线加外门 1,152 次、伙伴集合不同 11,520 次、伙伴集合相同且有外接 36,864 次，共 49,536 次。均至少省一根。封闭组中 256 次省两根，其余两组均由两根降至一根。 |
| [boundary](attempt-03/boundary.jsonl) | 三种伪报长度的容器子类被拒；两种取等阻塞例各四个方向均无局部动作，加一根闲置数据线后均能降一根。15 份早期种子与对照及各自的重标版本均通过，另逐列比较两张已知较窄表。 |

`by_width_and_saving` 每项为 `[原借用数,新借用数,省门数,出现次数]`。例如 `sparse` 首行的 `[1,0,2,512]`、`[1,0,3,512]` 表示 1,024 份 12 门表改写后各用 10 或 9 门。`contacts` 首行的 178+78 份双线消去和 896 份单线消去合计 1,152。对称变换和不同门表可能给出同一矩阵，次数按输入计。

**边界。** `boundary` 第 29、31 行对应双中继搜索的 `case=3,5`。给定 19 门、九线，统一界为 2，转换器保留两根；[另一项搜索](../2026-12-18-borrowed-pair/revisit-02.jsonl)在同一作用上分别给出单根 18 门和零根 15 门的四层表。故 `compress` 满足统一保证，不能用其输出认定单个矩阵的最低宽度。`reduce_one` 在等号处返回 `None` 也没有排除其他替换。一般下界、所有 n 的取等与跨块独占需要[形式化证明](../../theory/Q1Grover/BorrowedCap.lean)，有限测试仅支持实现与模型在所测输入上的一致性。

## 容器检查的失败对照

用新增的 `containers` 检查第二轮的 `compress`。列表和元组子类各在三个位置伪报长度为零，且元类将与内置类型的比较报告为相等。[实测](validation-before/containers.jsonl)：用在最外层时都被误接受，用在单层时都抛出 `RuntimeError`，用在门上时都抛出 `ValueError`。因此[断言失败](validation-before/containers.stderr)，[退出 1](validation-before/containers.exit)。第三轮在计算预算前逐层核对真实类型；这一修正仅涉及 `compress` 的非法输入处理。

以下命令在临时目录复现失败对照。先解开第二轮依赖，再用[对照快照](../2026-12-18-borrowed-audit/validation-before-source.tar.gz)加入新测试和修正前的转换器。

```bash
set -eu
d=apaper/result/2026-12-18-borrowed-cap
out=$(mktemp -d)
tar -xzf "$d/attempt-02-source.tar.gz" -C "$out"
tar -xzf "$d/../2026-12-18-borrowed-audit/validation-before-source.tar.gz" -C "$out"
status=0
(
  cd "$out" || exit 2
  unset PYTHONPATH PYTHONOPTIMIZE
  timeout 600 python3 -B -m apaper.code.borrowed_depth.check_cap containers
) > "$out/before.jsonl" 2> "$out/before.stderr" || status=$?
test "$status" = 1
grep -qx AssertionError "$out/before.stderr"
cmp "$out/before.jsonl" "$d/validation-before/containers.jsonl"
```

## 复核方式

Linux x86_64，CPython 3.12.3 标准库，无随机数。基线 `19764c33fc408c009acd6d61750d634164249dce` 加相应快照。输入见[首轮清单](inputs.sha256)和[追加清单](additional-inputs.sha256)。从仓库根目录执行：

```bash
set -eo pipefail
unset PYTHONOPTIMIZE
d=apaper/result/2026-12-18-borrowed-cap
sha256sum -c "$d/SHA256SUMS"
sha256sum -c "$d/inputs.sha256" "$d/additional-inputs.sha256"
for mode in control containers family sparse contacts boundary
do
  timeout 600 python3 -B -m apaper.code.borrowed_depth.check_cap "$mode" |
    cmp - "$d/attempt-03/$mode.jsonl"
done
diff -qr -x 'boundary.*' "$d/attempt-01" "$d/attempt-02"
diff -qr -x 'containers.*' "$d/attempt-02" "$d/attempt-03"
```

独立副本以当轮重新生成的输入复核，见[重放入口和总记录](../2026-12-18-borrowed-audit/README.md)。
