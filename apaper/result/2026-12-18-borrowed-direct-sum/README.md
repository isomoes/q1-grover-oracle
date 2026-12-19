# 四层 CNOT 直和分解：证据入口

2026-12-19，沿用 2026-12-18 系列目录。问题是：给定一张至多四层的有向匹配表，能否在原宽度、原标签上将它改为分块并行表，保持全部输入的作用，并逐次核对新增直连的门数来源？

## 结论与范围

[理论证明](../../theory/borrowed-factorization.md)给出任意有限宽度的构造。至多三层时可以直接删跨门；四层时先分配独立恒等线，再处理跨块返回。固定宽度和四层上限，门数最少的每张表都满足扩充块隔离。构造本身不求最少门数或最少借用宽度。

[测量前协议](protocol.md)与[程序记录](program.md)对应一次确定性实现核验。[首轮状态](attempt-01/status.json)记录主算和复算；[主算全遍历](attempt-01/primary/census.jsonl)与[复算全遍历](attempt-01/replay/census.jsonl)覆盖宽度 0 至 4 的全部有序四层表，共 $1+1+81+2401+390625=393109$ 张。各表均通过作用、匹配、分配及逐门计费检查。四线有 192 张表新增直连，合计 288 次，未出现换层。换层由[五线正反控制](attempt-01/primary/controls.jsonl)覆盖：正例从 8 门降至 3 门，保留 `0→4` 迫使 `0→1` 从第二层移至第三层。遍历按门表计数，同一矩阵可重复出现。

## 复核入口

在仓库根目录审计已有轮次：

```sh
python3 -B apaper/code/borrowed_depth/direct_sum/audit.py attempt-01
```

[审计器](../../code/borrowed_depth/direct_sum/audit.py)只读核对轮内文件、任务状态、控制与汇总等式。逐表模拟由[检查器](../../code/borrowed_depth/direct_sum/check.py)在实验运行时执行。主算与复算各用一份源码快照，算法相同；复算一致仍可能存在共同错误。接口、字段、控制、停止条件和另开轮次的方法见[程序记录](program.md)及[协议快照](attempt-01/protocol.md)。

Lean 模型与程序核验分开记录。`Q1GroverTest.DirectSum` 是[八个受限重建入口](../2026-12-18-borrowed-audit/README.md)之一；[测试文件](../../theory/Q1GroverTest/DirectSum.lean)有 81 项公理依赖检查。

本页不据 Python 通过情况判断 Lean 构建状态。各声明的假设、两块计费界与程序逐表等式的区别见[理论页](../../theory/borrowed-factorization.md)。
