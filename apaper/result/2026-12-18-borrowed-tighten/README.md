# 四层 CNOT 借用线收紧：实现核对

2026-12-18，Linux x86_64，Python 3.12.3 标准库。仓库基线 `19764c33fc408c009acd6d61750d634164249dce`；未提交实现及依赖以各轮源码快照为准。[预定协议](protocol.md)定义样本和判据。

## 结果

| 最终轮原始输出 | 观察 |
|---|---|
| [control](attempt-02/control.jsonl) | 4 份合法、9 份非法对照符合预期。六个既有块 n=5,6,8,9,12,15 的输出宽度分别为 1,1,2,3,4,5，与给定矩阵及 w(n) 一致。 |
| [six](attempt-02/six.jsonl) | 3,848 份用一根，1,152 份零借用，合计 5,000。零借用组恰为 4 种类型 × 2 种伙伴排列 × 12² 种外层满匹配。AA 交换伙伴子族与独立 144 份证书逐列计算所得矩阵多重集相等。 |
| [residue](attempt-02/residue.jsonl) | r=2…64，外层直放、伙伴外移、伙伴跨中层、全程闲线各 252 份，混合类型 63 份，共 1,071 份。前三区各省三门，闲线替换保持门数。 |

`attempt-01` 对照通过，六线检查退出 1（[错误栈](attempt-01/six.stderr)）：伙伴门移入目标层时旧中继仍占端点。按协议停止，未运行余数组。`attempt-02` 先移除中继的四门再搬移；检查器和协议不变，三轮退出码均为 0。每个目录中 `.exit`、`.stderr`、`.jsonl` 分别为逐轮状态、标准错误和标准输出。

结论：在协议覆盖范围内接受该实现。检查器复用冻结 `check_normalize.py` 的列模拟与匹配检查，独立于实现中的行更新；在原宽度补恒等检查每个输入基向量，含任意借用初态。反序跨中层样本同时允许正序移动，按正序优先核对。输入借用编号偏移一或两位，输出核对从 n 起连续。六线枚举固定重标代表，较大规模只测构造例。结果不证明一般界或紧例下界，也未执行其他实验或 Lean。

## 实现与复核

`apaper/code/borrowed_depth/tighten.py` 的 `tighten(n,b,layers)` 返回旧 `Result` 格式；`.data` 和 `.relays` 原样保留。超出 `worst(n)` 时按四层重建索引，正反各至多扫描一次中继，至多做一次移门、闲线替换或六线常数表改写。额外时间和空间均为 O(n+b)（按线号索引计），无搜索或证书依赖。复杂度来自遍历结构，未做计时推断。

仓库根目录执行，每轮限 600 秒，无随机种子；校验清单也覆盖两份原始输入、旧程序和检查器。

```sh
sha256sum -c apaper/result/2026-12-18-borrowed-tighten/SHA256SUMS
timeout 600 python3 -B -m apaper.code.borrowed_depth.check_tighten control
timeout 600 python3 -B -m apaper.code.borrowed_depth.check_tighten six
timeout 600 python3 -B -m apaper.code.borrowed_depth.check_tighten residue
```
