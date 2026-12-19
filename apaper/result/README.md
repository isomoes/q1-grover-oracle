# CNOT 电路研究进度与实验索引 · 2026-12-19

首篇论文研究可逆二元矩阵 $M$ 的原位实现。固定线号，允许任意两根线之间做 CNOT，同一层的门不能共用线路。借用位初态 $y$ 未知，电路须对所有输入实现 $(x,y)\mapsto(Mx,y)$。比较的是逻辑层数、CNOT 门数和借用位数。[选题记录](../synthesis/component-choice-2026-12-18.md)说明了与已有工作的区别。

## 首篇论文

| 问题 | 当前结论 | 证明与独立检查 |
|---|---|---|
| 什么时候能省层？ | 从 5 根数据线、1 根借用线开始，存在最少 5 层降至 4 层的矩阵。数据线少于 5 根时，任何深度、任何借用数都无改善。 | [最小规模证明](../theory/borrowed-minimum.md) · [小规模排除](2026-12-18-borrowed-minimum/README.md) · [五线枚举与振幅检查](2026-12-18-borrowed-depth/README.md) |
| 四层内多借一根线何时有用？ | 已给出每个数据宽度和门数上限下的精确条件。例如九线时，前三根分别从 14、19、24 门起能新增可实现的矩阵。 | [联合门槛](../theory/borrowed-budgets.md) · [门表转换器检查](2026-12-18-borrowed-cap/README.md) |
| 两边都能四层完成时，能否再省门？ | 首次可能发生在 8 根数据线。一个例子从 15 门降到 14 门，放宽至五层后只需 11 门。 | [固定目标计数](2026-12-18-borrowed-tradeoff/README.md) · [投影下界](2026-12-18-borrowed-projection/README.md) |
| 多个独立块如何分配资源？ | 四层内可先汇集独立恒等线，再按块分配。对一族五线实例，每份在四层要 12 门、五层要 9 门。 | [直和分解](2026-12-18-borrowed-direct-sum/README.md) · [门数差取等](2026-12-18-borrowed-penalty/README.md) |
| 只重排线路能否省层？ | 固定线号的置换深度为 0、3 或 6，借位不改变最优深度。 | [置换分类](2026-12-18-borrowed-permutation/README.md) · [五时隙删门](2026-12-18-borrowed-swap/README.md) |

这些结论给出了首次有效的条件和特定矩阵的最优值。对任意指定矩阵自动求出最优电路、实际硬件加速等问题仍需单独研究。

### 接下来要做的事

1. **完成证明复核。** [八入口工作区构建](2026-12-18-borrowed-audit/README.md#八个入口)和早期单入口独立构建有成功记录。[分批核验](2026-12-18-borrowed-audit/README.md#分批核验进度)在九线证书处中断。需按协议完成该项、核对分批源码，再从空项目缓存联合重建。
2. **确认论文贡献。** 按[查新记录](../landscape/report.md#2026-12-18首篇组件选型)复核同条件的先例，重点比较四层必要结构、最小规模与精确预算。优先权和投稿方向尚未确定。
3. **完成正文。** 按[候选结论与证据表](../evidence/2026-12-19-component-manuscript.md)补齐[论文](../../tex/index.tex)中的证明、引用和实验范围。区分已检查的定理、书面推导及有限枚举。

## 分项记录

- **四层结构与改写：** [消去借用位](2026-12-18-borrowed-rewrite/README.md) · [压缩宽度](2026-12-18-borrowed-tighten/README.md) · [门数预算](2026-12-18-borrowed-budget/README.md)。
- **宽度和有限证书：** [块下界](2026-12-18-borrowed-blocks/README.md) · [宽度](2026-12-18-borrowed-width/README.md) · [九线复算](2026-12-18-borrowed-nine/README.md) · [相容性检查](2026-12-18-borrowed-certificate/README.md) · [小规模](2026-12-18-borrowed-small/README.md) · [较大规模](2026-12-18-borrowed-larger/README.md) · [统一证书](2026-12-18-borrowed-profile/README.md)。
- **各级门槛：** [初筛](2026-12-18-borrowed-spectrum/README.md) · [稀疏实例](2026-12-18-borrowed-sparse/README.md) · [双中继取等](2026-12-18-borrowed-pair/README.md)。
- **不限深度的延伸：** [逐块补一门](2026-12-19-borrowed-surplus/README.md)已有书面证明和有限核查；[多副本构造](../theory/borrowed-many.md)已有[实验协议](2026-12-19-borrowed-many/protocol.md)，此快照未收录运行结果。两项均在八入口复核范围之外。
- **独立备选：** [单向链的逐边预算](2026-12-18-path-cx/README.md) · [线路顺序](2026-12-18-path-cx-order/README.md)。该模型限制 CNOT 的方向与距离。

## 哪些文件需要保留

按[模板](template.md)记录每次实验的协议、输入版本、原始输出和解释。已引用的失败记录、旧版源码快照、退出码及空错误流也要保留，审计程序会核对这些文件。新试跑可写入各实验的 `work/` 或仓库根目录的 `tmp/`；归档时只把复核需要的文件移入正式记录。虚拟环境、依赖缓存和编译产物留在本机。

2026-12-19 整理时按归档文件补齐了部分说明已引用的 `SHA256SUMS`。新增清单核对保存的字节，生成时间晚于实验；各轮原有的输入散列和运行状态保留原值。在仓库根目录核对[主线清单](2026-12-18-borrowed-audit/SHA256SUMS)：

```sh
sha256sum --quiet -c apaper/result/2026-12-18-borrowed-audit/SHA256SUMS
```

文件校验不能代替证明重建或实验重放。重放前先读[资源限制](2026-12-18-borrowed-audit/README.md#资源保护与使用次序)，禁止执行旧的整份九线判定和并行探索驱动。
