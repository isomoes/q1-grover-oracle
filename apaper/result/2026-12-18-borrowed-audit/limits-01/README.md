# 第一次核对资源保护

[协议](protocol.md) · [输入摘要](inputs.sha256) · [当时入口](source.tar.gz) · [后续修订](../limits-02/README.md)。2026-12-18 UTC。旧的 32 片探索和 16 片删门都没有重开。

| 步骤 | 结果 | 整组峰值，字节 |
|---|---|---:|
| [Tradeoff.First](q1-first-a/resources) | 退出 0，证明入口编译成功 | 520,650,752 |
| [根审计初版](q1-audit-a/resources) | 退出 1，[互斥控制误判](q1-audit-a/stderr) | 18,210,816 |
| [公理断言](axioms-a/resources) | 退出 0 | 339,066,880 |
| [修订的根审计](check-b/resources) | 退出 0，区分原中断与新分批构建 | 11,857,920 |
| [删门审计](swap-check/resources) | 退出 0 | 17,518,592 |
| [逐矩阵控制](tradeoff/limits/control/resources) | 和探索控制逐字节相同 | 20,004,864 |
| [删门控制](swap/limits/controls/resources) | 和第二次删门实验控制逐字节相同 | 13,967,360 |

前两项执行于本轮协议之前。[修订前脚本](check-a.tar.gz)错误地要求所有控制的标准错误为空；互斥测试刻意在服务中再请求同名服务，正确的拒绝会留下诊断。修订后只在该项比对嵌套命令的失败日志。目录复用、非法分片、要求 18 个工作进程分别被拒绝，退出 [1](duplicate.exit)、[2](invalid.exit)、[2](workers.exit)。本表七次 `high/max/oom/oom_kill/oom_group_kill` 全零。

此时仍需外层脚本检查服务是否触发过回收。下轮把检查移入统一入口。`source.tar.gz` 保留当时版本；复查时从仓库根运行 `python3 -EB apaper/code/borrowed_depth/verification/audit.py controls`，它同时读取两轮。实际重放用[第二轮的入口](../limits-02/README.md)。
