# 第三轮：在一般的候选域上连接三轮过滤

2026-12-18 23:45 UTC。[第二轮](batches-revision.md)中十二线通过，十五线在[连接三轮过滤处](batches-02/full-BorrowedProfile15/stdout)出现指数 258 的提示和 `maximum recursion depth has been reached`，随后引用的 `filter_ok` 未定义。该轮按约定停在十五线，九线未启动。两步整组峰值分别为 [1,705,095,168](batches-02/full-BorrowedProfile12/resources) 和 [1,793,667,072](batches-02/full-BorrowedProfile15/resources) 字节，均未发生回收、触顶或 OOM。

**修订。** 先在一般的 `Certificate`、候选域和三个检查结果上证明 `threeRounds`，使结论的形式直接为 `c.filters = true`。再代入原证书、候选域、三个定义相等式和三个证明。这样可单测具体证书与泛化引理的连接，避免在匹配 `&&` 与 `cert.filters` 时求值大表。保持递归限制、归约方式、区间和对外声明。[原协议](batches-protocol.md)和机器限额不变。

仓库根运行 `TMPDIR=/tmp/opencode bash apaper/code/borrowed_depth/verification/batch-run.sh batches-03`。核对生成的小样本和缺段负对照仍与 `batches-01`、`omit-02` 的原摘要相同。每个待检文件从工作区及独立解包根生成，比较原始字节。先分别检查十二、十五线的 `join` 文件，三个过滤结论只作局部参数，测试具体表的连接；限 60 秒、1024 MiB。两者均无诊断且退出 0 后，才依次完整核验十二、十五、九线（每份 1200 秒、4096 MiB）。任一失败即停，保留记录。条件测试不计为完整证明。
