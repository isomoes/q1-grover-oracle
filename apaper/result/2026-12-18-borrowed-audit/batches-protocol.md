# 旧证书按行和区间重检

2026-12-18 23:24 UTC。八入口[第一次独立构建](joint-01/clean.jsonl)在第 80 步 `BorrowedProfile12` 达到 3600 秒限时，[状态](joint-01/clean.stderr)为服务超时、进程收到 TERM。前 79 步完成，末步只有开始读数。服务摘要为 CPU 41.688 秒，峰值 3.5G；硬限 4 GiB，回收阈值 3 GiB。没有末尾的 `memory.events` 或 `memory.peak`，不能指定回收次数、断定 OOM 或把此现象外推为之前整机卡死的原因。保留整轮，不复用输出目录、提高内存限额或重跑该旧模块。

**问题。** 在不改变数学命题、矩阵、候选域、匹配次序、删项判据、上界门表和公理清单的条件下，分开内核归约能否使完整证明在机器资源内从头重建？依据是 `List.take_append_drop`：各连续区间的布尔全称检查和末尾长度证明合起来就是原来的 `all`。每段单独 `decide +kernel`，关闭并行 elaboration。初次过滤按位置分开，其余过滤按轮分开。十二线、十五线各有 34、82 个完整首层，分别再按每批至多 4、2 份分开。九线双中继有 284 个首层，末层取决于首层；初试每批 4 个。后者与逐矩阵 `Tradeoff.Boundary9` 是两份不同证书。其余耗时较长的 `Minimum.CoverData`、`Penalty.Rows` 已分批，先不动。

**安全。** 仍用 `verification/limited.sh` 限制整组进程，一核、禁交换、75% 回收阈值、至少保留主机一半内存。新构建内部另用 `verification/sentry.py` 等待子进程结束或收到本组内存事件。出现 `high/max/oom/oom_kill/oom_group_kill` 或计数缺失时，终止本任务的子进程组，外层再次记录并拒绝异常值。先在不制造内存压力的情况下用已存事件、人工缺项、模拟通知和短进程测试停止及状态传播。缺控制器或无保护时拒绝。超时、诊断非空、任何非零状态或任何压力读数都必须停止本次尝试，后续修订另记。禁止旧版整份九线判定及并发搜索。

**步骤。** 基线 `19764c33fc408c009acd6d61750d634164249dce`，锁定依赖同[原协议](joint-protocol.md)。从仓库根用 `python3 -EB apaper/code/borrowed_depth/verification/batches.py NAME [probe]` 从原冻结包派生检查文本。`probe` 只检验一份首轮位置、随后两次过滤和首批首层；双中继检查原过滤及首批首层。对每份先做该控制，检查内核拒绝删去一批的表。`apaper/theory/` 下每次用

```bash
v=../code/borrowed_depth/verification
bash "$v/limited.sh" NEW_DIR SECONDS 4096 python3 -EB "$v/sentry.py" lake env lean -j1 /absolute/path/to/certificate.lean
```

控制每份最多 240 秒，三张完整表每份至多 1200 秒，控制与正式版本均硬限 4096 MiB。只使用已编译的导入。若控制过慢或成本太高，可收缩重复工作或改进枚举；变更须另记，不放宽原数据检查。通过后以相同内核检查为活动源码，核对所有历史输入、派生规则及活动文本，另按八入口协议修订版用空的项目缓存做独立检验。实验记录只刻画本机资源，不直接充当数学证据。
