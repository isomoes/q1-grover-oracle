# 八个入口的受限构建协议

2026-12-18 22:10 UTC，沿用本地 12 月 19 日的[组件决策](../../synthesis/component-choice-2026-12-18.md)和[资源协议](../2026-12-18-borrowed-tradeoff/partition-protocol.md)。旧的四入口构建、三轮 Python 重放和此处的形式证明分别计数。

**问题。** 固定源码、工具链及依赖，能否由空的项目构建缓存独立编译四层联合门槛、任意深度最小性、置换深度、五时隙删门、一般直和、第 7 类门差、逐矩阵首次门数和全期限投影证明？入口依次为 `Q1GroverTest.{Borrowed,Minimum,Permutation,Swap,DirectSum,Penalty,Tradeoff,Projection}`。默认项目入口及其他组件不在计数内。初步静态清点 249 个本地文件，681 条公理查询。工作区已分步开发和查询过证明。本轮的判据是从快照重建全部目标、核对导入闭包、退出状态和公理依赖。

**固定条件。** 基线 `19764c33fc408c009acd6d61750d634164249dce` 加本轮源码归档。Linux x86_64，CPython 3.12.3 标准库，Lean 4.31.0，三份配置以快照为准。校对锁定的各依赖修订及受版本控制的文件，无随机性。只共享 `.lake/packages` 及工具链。活动证书必须为 [boundary-02](../2026-12-18-borrowed-tradeoff/boundary-02/) 的分批版。禁用未分批的九线判定，不并行启动其他主任务。

**步骤。** 仓库根执行 `python3 -EB apaper/code/borrowed_depth/verification/rebuild.py plan`，核对闭包、声明、公理格式，确认修改、漏编、重复公理名等控制能被拒绝。`… rebuild.py workspace NEW_DIR` 为已有项目缓存补编两个更新的测试，再将八入口合建。`… rebuild.py clean NEW_DIR` 从独立解包根执行，必须没有 `.lake/build`。仅使用受限运行器，按本地导入的拓扑顺序，每次 `lake build MODULE` 只新建一个本地模块，再额外运行一次八入口联合命令；本地模块不得遗漏、重复。最后对新四组证明逐组执行 `lake env lean -j1 QUERY.lean`，按 [guards.py](../../code/borrowed_depth/verification/guards.py) 重生成公理断言，要求与归档逐字节相同。每步记录原始输出、命令、资源、退出状态；用 JSONL 保存各步原始文本。工作区可以复用本地缓存，独立轮禁止复制任何本地编译产物。

**限额和停止。** 逐模块独占服务，一核、禁交换、至多 128 个任务，启动前核对可用内存及祖先组余量，按硬限的 75% 设置回收阈值。一次最多 3600 秒，通常 4096 MiB；两份分批证书各 6144 MiB；在旧构建中用时超过 100 秒的三份证书及五层端点有限检查允许 8192 MiB。公理查询各 180 秒、2048 MiB。若预算不足、`high/max/oom/oom_kill/oom_group_kill` 任一非零或缺失、命令非零退出、诊断非空、缺完成行或内容有异，立即停止并保留现场，不自动提额重试。`memory.peak` 是进程组峰值，读数包括缓存影响；不将计时用于比较机器性能。修订要另开目录。总用时上限三小时；没有合格的受限环境便停止，不降级为无保护构建。

**静态检查更正，22:11 UTC。** 首次 `plan` 在编译前拒绝 `Tradeoff/First.lean` 第 7 行的英语注释 “must already admit a four-layer implementation”。将该单词改为 “support”，保留对全部文件含注释的严格扫描。检查器补报文件名。受限重编此注释影响的 `Tradeoff.First`、`Projection.Family`、`Projection.Rigidity` 后才进入工作区检查。
