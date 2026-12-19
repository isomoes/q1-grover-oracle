# G=14：一个八线 15 门、九线 14 门的矩阵

2026-12-19（本地，UTC 2026-12-18）。[测前协议原件](a1/protocol.md) · [含补充的协议](protocol.md) · [算法与完备性](method.md) · [代码](../../../code/borrowed_depth/tradeoff/fourteen/)。

固定线号、全连接、四层有向 CNOT 匹配，额外线任意输入、严格归还。以低位为第 0 线，按输出线列出十进制行掩码：

```
M                 = [81,27,141,55,80,47,64,128]
inverseTranspose  = [39,34,36,46,59,14,92,164]
```

每格按 `控制→目标` 读。层内顺序无关。

| 层 | 九线，M ⊕ I | 纯八线，M |
|---|---|---|
| 1 | 0→8，1→5，3→2 | 0→1，2→5，4→3，6→7 |
| 2 | 0→2，4→3，8→1 | 3→1，4→5，6→0，7→2 |
| 3 | 0→8，2→5，3→1，6→4 | 1→5，3→2，4→0，6→7 |
| 4 | 4→0，5→3，7→2，8→1 | 0→2，5→3，6→4 |

[独立计数](both.out)第 5、6 行给出全部四层解。八线的 35,247,969 对外层经必要条件剩 31,490 对，完整直方图 `{15:1}`。九线的 717,436,225 对剩 383,452 对，完整直方图 `{14:1,15:1,16:2}`。所以两种宽度的最小值分别为 15 和 14，最优表各唯一。九线第 8 位归还自身；按全部 256 或 512 个输入重放正表及逐门反向的逆转置表。四层内每层至多 4 门，两者都不可能缩到三层。该例给出同矩阵 `k_*=0, k_14=1`。

## 主搜索范围

[原始输出](a1/search.out)第 6 行：第 220,424 个代表，`middle=57, serial=26798`，生成序号从零开始，命中名次从一开始。末行 `complete=true`：

| 纯八线最少门数 | ≤14 | 15 | 16 | 不可达 | 合计 |
|---|---:|---:|---:|---:|---:|
| G=14 候选表代表数 | 254407 | 1 | 0 | 1416 | 255824 |

[独立分母](a1/count.out)逐中间层代表列出编号、轨道数、稳定子各元素的不动点数（首个为恒等）；对每行的不动点数取平均，再逐行相加。与主搜索总数一致。`≤14` 只要求返回可重放的可行表。未见 14→16 仅限原候选生成器覆盖的表；没有把表数解释为不同矩阵数。命中后未触发协议中无命中时对所有不可达项的第二算法复查。全量分类有同源快照重放，命中另有双宽独立搜索。无需依赖其他预算的排除来确立这个例子。结果为有限组件计算，未做 Lean 验证。

## 执行与复核

Linux x86_64，Python 3.12.3，基线 `19764c33fc408c009acd6d61750d634164249dce` 加未提交快照。`a1/` 和 `replay/` 的 `meta.json` 含输入散列、子命令、退出码、累计秒数。`a1/control.json` 是上级 `attempt-01/workspace/part-09.jsonl` 的唯一 candidate 行。生成器只需要快照内的 `search.py`、`width.py`，以空模块隔离未使用的 `regional`；独立算法为快照 `solve.py`。无随机性。`SHA256SUMS` 覆盖两轮及补充输入和原始计数。

仓库根下只读复核（无需编译器）：

```sh
bash apaper/code/borrowed_depth/verification/limited.sh NEW_DIRECTORY 1200 1024 \
  python3 -B apaper/code/borrowed_depth/tradeoff/fourteen/audit.py a1 replay
```

核对散列、逐字节重放一致性、遍历生成器核对序号与分母、独立重算命中双宽直方图和重放两表。全量 C++ 分类的重新计算需以下环境。预检 `g++ --version` 退出 127，系统无该编译器；Context7 配额耗尽，工具文档未核对。使用 PyPI 的 ziglang 0.13.0 x86_64 轮包，下载、按 SHA-256 校验、解压及赋执行权限均退出 0。原运行用 Python 内联解压和 `chmod +x`，等效步骤封为 `toolchain.py`。编译器、缓存与二进制已清理。以下命令在本结果目录：

```sh
curl -fsSL https://files.pythonhosted.org/packages/0c/b7/ecfdce6368cc3664d301f7f52db4fe1004aa7da7a12c4a9bf1de534ff6ab/ziglang-0.13.0-py3-none-manylinux_2_12_x86_64.manylinux2010_x86_64.musllinux_1_1_x86_64.whl -o zig.whl
python3 -B toolchain.py
```

以下仅记录原始命令，除注明外在仓库根执行。首轮与重放均先检查恒等、单门、已知不可达、已知 15→16 例；四项均通过。编译与搜索各自限进程地址空间 2.5 GB、亲和性 4 核，串行批处理，编译和搜索共享 2690 秒。独立补充为单进程。现行复核使用上面的整组限额；请勿直接运行旧归档里的全量任务。

| 命令 | 退出码及证据 |
|---|---|
| `python3 -B apaper/code/borrowed_depth/tradeoff/fourteen/run.py a1` | 0，[首轮](a1/meta.json)，122.79 秒 |
| `python3 -B apaper/result/2026-12-18-borrowed-tradeoff/fourteen/a1/run.py replay` | 0，[快照重放](replay/meta.json)，107.30 秒；`cmp` 两份 `search.out` 退出 0 |
| `timeout 180 python3 -B count.py > count.out`（`a1/`） | 0，补充分母 |
| `timeout 1200 python3 -B both.py > both.out 2> both.err`（本结果目录） | 0，0–3 线逐项穷举对照通过，双宽复算通过 |
| 上述 `audit.py a1 replay` 命令，标准输出和错误重定向到本层 `audit.out`、`audit.err` | 0，[审计输出](audit.out)，错误流为空；本层 `sha256sum -c --quiet SHA256SUMS` 亦退出 0 |

无实验轮失败或超时。`a1/` 与 `replay/` 保留原协议，补充协议另存于本层。
