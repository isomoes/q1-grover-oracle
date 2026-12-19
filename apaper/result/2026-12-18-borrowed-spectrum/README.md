# 九线、两条中继的四层证书

## 运行前协议（2026-12-18）

问题：为分级借用预算的组合构造找一个 `Combine.Block 9 2`。沿用[模型](../../theory/borrowed-normal-form.md)及[已有证书](../2026-12-18-borrowed-profile/README.md)：全连接 CNOT 匹配、固定输出线、任意借用输入严格归还。四层门表给出上界；下界要求在更大电路中保持该块时，两个不同的源都必须向独立恒等线发送。以 [Certificate.block](../../theory/Q1Grover/BorrowedProbeBlock.lean) 的 Lean 证明为成功判据。

先重核八线两中继正例；加一根空闲数据线时应因独立恒等坐标被拒绝。随后从九线三循环 $(a,c)=(2,0)$ 删除第三个额外门，原线号 $0,1,2,3,4,5,6,7,8$ 依次改为 $0,1,4,2,3,5,6,7,8$。若失败，尝试把八线正例各层中一门的一个端点换为第九线（每层可不换），按改动层数递增，最多追加 80 例。首份通过即停，不估计总体比例。

逐输入重放五层数据门表和四层展开（含借用位），检查匹配、矩阵、逆转置配对、原见证未被误删。控制或一致性失败即中止。按 `profiles.py` 逐轮约束首尾层，最多 20 轮，每侧至多 1000 个匹配、至多 5000 对；超过即记为预算不足。按 `supportedInner` 和 `reach`，依次试深度 0、1，即最多追踪两次伙伴，检查外层唯一和两个源、两个靶的 `onlyPair`。记录匹配数、候选深度、端点选项和失败原因。筛选未通过只表示本方法未取证。无随机数，Python 总预算 180 秒；Lean 单独构建，预算 180 秒，目标 10–60 秒。

基线 `19764c33fc408c009acd6d61750d634164249dce` 加源码快照，Linux、CPython 3.12.3 标准库、项目 Lean 4.31.0。仓库根目录运行：

```sh
timeout 180 python3 -B apaper/code/borrowed_depth/spectrum.py > apaper/result/2026-12-18-borrowed-spectrum/search.jsonl
```

从首份成功记录填写 `BorrowedProfile9Two.lean`，在 `apaper/theory/` 运行 `timeout 180 lake build Q1GroverTest.BorrowedProfile9Two`。仅核验该块和公理依赖，不做全项目审计。

## 运行日志

2026-12-18：首轮退出 1，[部分结果](search.jsonl)、[源码](first-source.tar.gz)。两项对照通过；`extend-8` 改掉 $V$ 中指向线 2 的门，提取伙伴时报 `KeyError: 2`。该轮未完成。增加伙伴门存在性检查，缺失时记 `missing gate`，保持原预算与顺序重新运行：

```sh
timeout 180 python3 -B apaper/code/borrowed_depth/spectrum.py > apaper/result/2026-12-18-borrowed-spectrum/retry.jsonl
```

重跑退出 0，[源码](retry-source.tar.gz)、[记录](retry.jsonl)。去掉两项对照后，81 例中 `ambiguous` 4、`budget` 27、`identity` 2、`missing gate` 27、`partners` 21。第 3 行 `drop-third` 的 `meet` 为 25；两个深度均有 12 对首尾匹配存活，即使指定首尾的端点选项唯一也不能据此证明外层唯一。

**追加探索（2026-12-18，观察上述结果后）。** 固定两条中继。分别从 `drop-third` 和八线补空线出发，每层可不动或将一门的一个端点换成该层唯一未占用的可用数据线。预先要求 `checkPath` 的伙伴门和外层占用条件，排除已测门表及独立恒等线。按正向与对偶行重之和递减、门表字典序递增取至多 120 份不同目标，优先考察传播更广的情形。其余检验、停止及时间预算不变；仅对所选目标做逐输入验证和截面筛选。

```sh
timeout 180 python3 -B apaper/code/borrowed_depth/spectrum.py extra > apaper/result/2026-12-18-borrowed-spectrum/extra.jsonl
```

追加运行退出 0，[源码](extra-source.tar.gz)、[结果](extra.jsonl)。120 份中 61 份超过匹配预算、59 份仍有歧义。`extra-4`、`extra-28` 的四个端点在深度 1 已唯一，外层仍有两对；两者都存在只参加一门的数据线。

**局部修补（2026-12-18）。** 只以上述两份为种子，逐层把空闲线与某个端点交换，或交换同一层的两个端点，保留两条中继各自的 $U,V$ 门方向与伙伴占用条件。优先保证每根线至少参与两次，再按行重和排序，最多 100 个新候选。预算和停止条件同上。

```sh
timeout 180 python3 -B apaper/code/borrowed_depth/spectrum.py repair > apaper/result/2026-12-18-borrowed-spectrum/repair.jsonl
```

局部修补退出 0，[快照](repair-source.tar.gz)、[结果](repair.jsonl)。100 例中 25 份超过预算、75 份外层未定。两种种子的邻域都未取证。

**分散空位（2026-12-18）。** 固定 $U$ 为 $(0,4),(1,5),(6,7)$，$L$ 空位为 6 或 7，$R$ 空位取 $V$ 的第三门端点之一。要求四层空位互异、两组伙伴均不同于对应的另一侧伙伴，$L,R$ 分别从 $y$ 向伙伴和从伙伴向 $x$ 发送，其余一门连接两根伙伴线。按正向和对偶行重之和优先，兼顾不同 $V$，仅取 160 例；记录首个额外存活的首尾层，便于分析歧义。其他控制、预算和停止条件同上。

```sh
timeout 180 python3 -B apaper/code/borrowed_depth/spectrum.py spread > apaper/result/2026-12-18-borrowed-spectrum/spread.jsonl
```

分散空位运行退出 0，[快照](spread-source.tar.gz)、[结果](spread.jsonl)。前两行是对照，之后 16 份超过预算、48 份有歧义，第 65 份候选命中后停止。以上分类均按各次 JSONL 去掉前两行后对 `status` 直接计数。每次源快照均含入口和五个本地依赖，按对应版本解包到同一目录即可独立执行。快照命令（仓库根目录，`NAME` 为各次前缀）：

```sh
tar -czf "apaper/result/2026-12-18-borrowed-spectrum/${NAME}-source.tar.gz" -C apaper/code/borrowed_depth spectrum.py profiles.py refine.py propagate.py saturated.py width.py
```

## 证书核对

`spread.jsonl` 第 67 行 `spread-65` 给出四层展开和矩阵。对应数据门的四层空位依次为 7、8、6、5。五层数据门表重放全部 512 个输入，四层展开重放全部 2048 个输入。六轮收缩后左右匹配数为 16、30，480 对中 `meet` 留下 19 对，`trials[0].outer` 为 1。`depth=0` 已使用一次 `supportedInner`，通过 `reach 0` 检查伙伴在另一侧能否达到对应行。线 0、1、2、3 各自唯一的端口对依次为 $(-5,-3),(-6,-4),(1,8),(2,5)$，负数表示控制，正数表示目标，绝对值减一是伙伴编号。结合首尾层，两个源的内部伙伴为 4、5，两靶的内部伙伴为 7、4。由此检验两条外部路径 $0\to2$ 和 $1\to3$。

这是一份存在性证书。其他候选的歧义或超预算不排除同样的下界，搜索也没有验证各级预算的组合结论。

## Lean 核验与归档

[九线证明](../../theory/Q1Grover/BorrowedProfile9Two.lean)中 `Q1Grover.Borrowed.Profile9Two.block : Combine.Block 9 2` 已通过。第五、六轮右侧相同，证书共用 `right5`。`filter_ok`、`outer_ok`、`paths_ok`、源互异及 `Table.Checks` 都由 `decide +kernel` 检验。`cert.block` 再从必要条件推出下界，从四层门表推出上界；Lean 不执行 Python。

在 `apaper/theory/` 运行以下命令，两次均退出 0。[首次构建](first-build.log)复用已编译依赖，证书模块 19 秒、测试模块 1.7 秒。将公理列表写为 [`#guard_msgs` 断言](../../theory/Q1GroverTest/BorrowedProfile9Two.lean)后[独立重建](audit.log)通过。前三个检查及 `verified` 仅用 `propext, Quot.sound`，`block` 另用 `Classical.choice`。未运行总审计。

```sh
timeout 180 lake build Q1GroverTest.BorrowedProfile9Two > ../result/2026-12-18-borrowed-spectrum/first-build.log 2>&1
timeout 180 lake build Q1GroverTest.BorrowedProfile9Two > ../result/2026-12-18-borrowed-spectrum/audit.log 2>&1
tar -czf ../result/2026-12-18-borrowed-spectrum/lean-source.tar.gz lean-toolchain lakefile.toml lake-manifest.json Q1Grover/Borrowed*.lean Q1GroverTest/BorrowedProfile9Two.lean
```

[Lean 源快照](lean-source.tar.gz)含工作区借用线模块及本项审计；仅上述目标的依赖经过这次构建。各次源快照、原始结果和日志的 [SHA-256 清单](SHA256SUMS) 在本目录用 `sha256sum -c SHA256SUMS` 核对。
