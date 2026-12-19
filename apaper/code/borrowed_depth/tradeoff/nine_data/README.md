# 九数据线固定目标计数

[协议](../../../../result/2026-12-18-borrowed-tradeoff/nine_data/protocol.md)；
[实验记录](../../../../result/2026-12-18-borrowed-tradeoff/nine_data/README.md)。
从仓库根运行 `bash apaper/code/borrowed_depth/tradeoff/nine_data/run.sh newrun`，
参数须为新目录名。脚本复制当时的 `../independent/solve.py` 和两张来源表，
在结果子目录运行 `check.py`，失败也保留日志。仅需 Bash、GNU time、
coreutils、Git、Python 3.12 标准库。无随机性。

## 完备性审计

记列向量上的作用为 $T=RBAL$。每层为对合。固定首尾后令 $S=RT$，
则 $BS=AL$。设 $D(X)=X^{-T}$，它保持乘法次序，在匹配层上反向每条边。
`reciprocal` 逐行解与原行的点积条件。对每个 i：

- 若 i 非 B 的靶，$S_i=(AL)_i$，必是 $L_i$ 或 $L_i+L_j$；
- 若 i 是 B 的靶，则 i 非 D(B) 的靶，故 $D(S)_i$ 对 D(L) 满足同一条件。

`index` 为各行及可能取值记录 L 的位集；同行两种条件取并，各行取交。
这一步只删除不可能的外层对。`complete` 递归选择最小未定线在 A 中空闲
或与每个剩余伙伴按两个方向匹配，故无重漏。每确定一行，计算
$(AL)_i+S_i$：零表示 B 没有指向 i 的门，否则必须唯一等于某行 $S_j$
（S 可逆），并占用 j 和 i。拒绝自环、冲突和缺行。到叶子所有行都满足
矩阵等式，所以每叶恰为一张完整门表。空层也覆盖。位集只索引单层，
不保存外层对矩阵。`check.py` 对每个最优解用逐位模拟独立核查。

## 冻结版本重放

在结果 `first/` 中运行 `bash ../../../../code/borrowed_depth/tradeoff/nine_data/replay.sh`
。重放只读冻结输入，以管道比较输出。同目录运行
`python3 -EB ../../../../code/borrowed_depth/tradeoff/nine_data/audit.py`
可快速检查匹配总数公式、门表唯一性、符号行运算和记录一致性；快速检查不重算下界。
