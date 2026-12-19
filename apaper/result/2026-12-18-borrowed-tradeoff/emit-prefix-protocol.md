# 分段证明：生成与核验

2026-12-18 21:32 UTC。[局部表预筛](prefix-01/plan/stdout)选用八线位置 `[5,6]`、九线 `[8,5,0,6]`。位置子集按域大小顺序排列，在单组 `2 × 首层数 + 首尾对数 ≤ 120` 的二至四位置子集中，按局部表数、最大单组分值和位置序列取字典序最小值。八、九线分别 50 和 482 份局部表。按原顺序贪心打包，每批同样的分值上限 120，另限 24 份局部表。权重仅用于调节计算量。

依[先分组协议](prefix-protocol.md)，仓库根 `run DIR 180 512 env PYTHONPATH=apaper/code/borrowed_depth python3 -B apaper/code/borrowed_depth/tradeoff/emit_prefix.py N probe` 生成两个样本，在 `apaper/theory/` 下 `run DIR 600 4096 lake env lean -j1 FILE.lean`。先八后九。正式生成去掉 `probe`，在本工作区与独立解包根各生成一次，比较后才安装为 `Q1Grover/Tradeoff/BoundaryN.lean`，各自在 `apaper/theory/` 下 `run DIR 3600 6144 lake build Q1Grover.Tradeoff.BoundaryN`。低于回收阈值的小样本只授权执行有硬上限的全量验证。一次只运行一个检查器。保留超限、类型错误及其调整，沿用[原资源协议](partition-protocol.md)。

核对时把新文本中的导入、生成器名、异步选项、分批证明和调用 `Prefix.cost_bound` 的变化逆转，要求与 `boundary-01` 两份输入相同。通用覆盖引理由 `Prefix.fill_of`、`complete`、`cost_bound` 及 `Intervals.join`、`finish` 提供。对每个正解仍用原判据与 `same_matrix`。旧 `dispatch` 的一次性归约没有在此轮执行。
