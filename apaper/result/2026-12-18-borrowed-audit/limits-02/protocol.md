# 对旧实验入口的补充保护

2026-12-18 21:44 UTC。接[首轮协议](../limits-01/protocol.md)。先前脚本已经限制整组，但当命令正常退出、仅 `memory.high` 有事件时需要外层检查。修订后，受限服务自身在退出时核对五种计数，任一非零或缺失即报错。**不再人为制造内存压力来测试回收。** 用已有的 `probe8/resources` 和正常日志测试判断式。沿用[资源条件](../../2026-12-18-borrowed-tradeoff/partition-protocol.md)，所有任务串行。旧版管理器、独立求解器入口、九线入口以各自归档为准。

**验证的问题。** 更换入口、禁止并发后，能否复算指定输出，并继续完整核查原始证据？比较冻结字节和退出状态，不比较速度。基线见 `revision`，叠加 `source.tar.gz`，Linux x86_64，CPython 3.12.3 标准库，无随机数。以下命令从仓库根执行，`D` 是本轮绝对目录，`C=apaper/code/borrowed_depth`，`run` 是 `bash "$C/verification/limited.sh"`：

1. 拒绝非法限制（上限 8193 MiB、时限 0），不创建输出目录；确认退出 19 的传递。用 `run "$D/check" 180 512 python3 -B "$C/tradeoff/audit.py"` 及同限额的 `tradeoff/independent/audit.py` 核查已归档的求解器、生成器、证书和失败对照。再从 `nine_data/first` 核对 `nine_data/audit.py`。首轮结果已包含独立计数器全部五例。
2. `bash "$C/tradeoff/independent/run.sh" "$D/independent" 18` 只跑短控制及分片 18 固定目标（原 300 / 600 秒，各加 15 秒清场，2048 MiB）。`bash "$C/swap/run.sh" "$D/swap"` 和 `bash "$C/tradeoff/run.sh" "$D/tradeoff"` 只跑默认控制。逐字节比对原控制和分片输出。禁止重新发起 32 片探索、16 片删门或整份旧九线内核判定。
3. `run "$D/fourteen" 1200 1024 python3 -B "$C/tradeoff/fourteen/audit.py" a1 replay` 复核候选分母及命中两侧，需和原 `fourteen/audit.out` 相同。复核直和、五层门差及早期冻结证据，限 512 MiB、各 180 秒。九数据线已留存独立计数结果及重放，本轮仅检查冻结证据与上界门表。

任何非预期失败、输出不符、回收或超限均停止当前轮，保存日志。旧的 `independent/freeze.sh` 已完成一次性封存；现在只从原包读取，禁止再次冻结到原目录。所有历史脚本以原始摘要核对，不把新入口的资源表现归给历史轮次。
