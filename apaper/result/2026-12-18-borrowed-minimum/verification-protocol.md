# 追加审计：任意深度下的最小分离规模

2026-12-18 UTC。前五步程序及工作区增量构建已有结果。本次检验两件事：给定固定源码，能否重建五步程序的输出和 Lean 覆盖证书？从空项目缓存开始，能否同时核验[原四层结论](../2026-12-18-borrowed-audit/README.md)及[任意深度的断言](../../theory/Q1Grover/Minimum/Separation.lean)？

**输入与环境。** 基线 `19764c33fc408c009acd6d61750d634164249dce`，叠加原 `lean-source.tar.gz` 及本次 `verify-01/source.tar.gz`。后者保存本协议、追加研究的 Lean 代码、测试、五步程序、覆盖证书生成器和[重放入口](../../code/borrowed_depth/minimum/replay.sh)。沿用原 Linux x86_64、CPython 3.12.3 标准库、Lean 4.31.0、Mathlib v4.31.0 和锁文件。以原 `census.jsonl` 为输入。前五步的 `rows.jsonl` 和已纳入证明的 `CoverData.lean` 只供最终比较。输入哈希按仓库相对路径记录。

**程序。** 在新副本中从根目录执行 `bash apaper/code/borrowed_depth/minimum/replay.sh NEW_DIR`，禁止复用已存在的目录。依次重算 `catalog`、`projection`、`independent`、`filters`、`local`，保留原时限 120、300、300、180、240 秒；各步读本轮新输出。再运行 `timeout 120 python3 -B apaper/code/borrowed_depth/minimum/emit_cover.py`。每项要求退出 0、stderr 为空、stdout 非空且与原件逐字节相同。最后一项和前五步的各个计数都不作 Lean 假设。

**形式证明。** 在另一新副本的 `apaper/theory/` 中只复用 `.lake/packages`，先确认不存在 `.lake/build`，再运行 `timeout 3600 lake build Q1GroverTest.Borrowed Q1GroverTest.Minimum`。要求退出 0、构建成功，检查新旧两组本地模块的导入闭包与实际构建列表一致。逐一核对本次源码中 `theorem` 开头的公开声明与测试中的公理断言；检查没有占位证明、项目自定义公理和 `native_decide`。工作区另用 `timeout 3600 lake build Q1Grover Q1GroverTest Q1GroverTest.Borrowed Q1GroverTest.Minimum` 检查与原默认目标能否共存。

**停止和解释。** 两项可独立执行；任一控制、构建或比较失败，停止对应任务，保留快照、输出和退出状态，修订另开目录。原三轮记录保持原样。审计只说明固定输入可复现、指定形式化命题已核验。外部优先权、其他门集及任意矩阵的全局综合最优性均不在核验范围。
