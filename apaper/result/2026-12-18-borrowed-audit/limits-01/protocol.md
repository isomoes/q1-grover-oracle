# 内存限制与受保护的实验入口

2026-12-18 21:39 UTC。只查已完成的探索和删门实验是否能在保留所有历史输入和输出时更安全地复核。原范围 `[0,31]` 和六线 16 片不重跑。旧入口见各自不可变源码归档，活动入口默认只跑控制，需要显式选择 `all` 或八线的单个分片。两者均从仓库根执行，运行时都必须通过[受限服务](../../../code/borrowed_depth/verification/limited.sh)，见[原资源协议](../../2026-12-18-borrowed-tradeoff/partition-protocol.md)。

1. 用 `bash apaper/code/borrowed_depth/tradeoff/run.sh NEW_DIR` 和 `bash apaper/code/borrowed_depth/swap/run.sh NEW_DIR` 各一次。每次只允许一个控制，分别 300、120 秒，硬限 2048 MiB（另加 15 秒用于进程退出）。比较原始 JSONL 与 `tradeoff/attempt-01`、`swap/attempt-02` 对应的工作区控制；`stderr` 必须空、`exit` 为 0、`high/max/oom/oom_kill` 全零。重复目录、非法分片及 `SWAP_WORKERS=18` 须被拒绝，不能启动新主任务。
2. `bash apaper/code/borrowed_depth/verification/limited.sh DIR 180 512 python3 -B apaper/code/borrowed_depth/tradeoff/audit.py`，以及 `python3 -B -m apaper.code.borrowed_depth.swap.audit` 的同限额版本。第一版检查器和工作区 `Tradeoff.First` 日志在本协议前已保存：前者因互斥负对照按设计产生一条拒绝诊断而失败，修订为只对此控制要求与嵌套调用的失败日志逐字节相同。其余控制仍要求无诊断。首轮无 `build.exit` 的事实不得更改；单独检查新轮两次退出码和资源。
3. 失败立即保留，修正后另开目录。哈希和机器计数为可复核记录，不推断上轮卡死原因。若非零退出、资源信号或源文件对照不相符，不能声称完成该步。新的限制只作用于通过这些入口启动的任务。
