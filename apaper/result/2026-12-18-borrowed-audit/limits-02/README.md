# 受限串行入口：控制与旧证据复核

2026-12-18 UTC。[测前协议](protocol.md) · [基线](revision) · [入口快照](source.tar.gz) · [输入摘要](inputs.sha256) · [逐组日志](manager.log) · [结果目录](results/)。

**结论。** [串行驱动](../../../code/borrowed_depth/verification/controls.sh)完成，见[末行](controls.log)及[总退出 0](exit)。13 次受限服务中，[退出 19](results/nonzero/exit)是预设对照，其余均为 0。按各步的 `resources` 取 `memory.peak` 最大值为 [71,507,968 字节](results/penalty/resources)，约 68.2 MiB。13 次均 `high/max/oom/oom_kill/oom_group_kill` 全零。这个峰值只覆盖下列项目，旧实验和后续证明重建单独计。

- [拒绝超过 8 GiB](results/cap.exit)、[零秒](results/wall.exit)和[已有回收日志](results/reclaim.err)均按预期退出 125。最后一项直接用旧 `probe8` 的 `high 491` 测试判断式，未对机器再次施加内存压力。
- [逐矩阵](results/check/stdout)、[独立全宽计数](results/check-independent/stdout)、[九线](results/check-nine/stdout)三项审计正常。只重算独立计数器的控制和[分片 18](results/independent/18.out)，以及[删门](results/swap/controls.jsonl)、[探索](results/tradeoff/control.jsonl)的默认控制，分别与原输出逐字节一致。
- [14 门补查](results/fourteen/stdout)复算分母和目标两宽直方图；另核对[直和](results/direct/stdout)、[五层门差](results/penalty/stdout)、[原三轮快照](results/frozen/stdout)和[置换与删门](results/swap-check/stdout)的证据。没有重跑完整探索或旧九线内核判定。

仓库根执行 `python3 -EB apaper/code/borrowed_depth/verification/audit.py controls` 只读核对这两轮。若要重复本轮控制，执行 `bash apaper/code/borrowed_depth/verification/controls.sh NEW_DIRECTORY`。此命令在原工作区使用既有实验记录，每次只启动一个受限服务；应选不存在的输出路径。控制器不全或主机和祖先组余量不足时停止。归档含旧脚本；硬限、互斥和状态拒绝依赖[活动运行器](../../../code/borrowed_depth/verification/limited.sh)。
