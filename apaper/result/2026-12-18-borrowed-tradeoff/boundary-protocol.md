# 八、九根数据线：最低门数附近的证书

2026-12-18 UTC。[扩展预筛](extend-01/workspace.jsonl)完成后、编译前确定。四份表都通过全输入核对。现在要用两个短的纯数据下界，加上一个一般结构引理，确定出现同期限省门所需的最少门数。这里的“最少”取遍目标矩阵，且要求这些目标在不借线时已有四层解。

1. 为数据线数 $n=8,9$ 分别生成一份证书。每份有一张纯数据门表、一张借一根的门表，和**仅针对纯数据宽度**的费用下界。首尾分别有 1,010 和 4,726 对待核，预筛一次追踪已达到 30 和 32 个端点。故两份都用 `accepts 0`，让内核检验一个伙伴。门表来自 [14 门例](fourteen/both.out)和[指定的扩展](extension-protocol.md)。用 `same_matrix` 核对两边是同一个作用。分片 18 的原两份证书不变。
2. 对借用一边，优先证明一般命题：若四层的同一矩阵可因借线严格省门，较小的门数 g 满足 $2g\ge n+20$。理由是 $2g\le n+19$ 时只能有一个不可省的中继；把普通中间层的门数降到最少后，中继所在的子电路预期至多用七根数据线。用直和投影和每层容量排除。这个论证不依赖搜索器。若结构证明未通过，则按已检查到的范围给结论，另行记录补充核验。
3. 在仓库根，$n=8,9$，依次执行：

```bash
PYTHONPATH=apaper/code/borrowed_depth timeout 180 python3 -B apaper/code/borrowed_depth/tradeoff/boundary.py "$n"
```

源码、门表输入和本协议先归档。工作区与独立解包环境各生成一次，输出与 `apaper/theory/Q1Grover/Tradeoff/Boundary$n.lean` 须逐字节一致。保存各次退出值和错误输出。然后在 `apaper/theory/` 执行：

```bash
timeout 3600 lake build Q1Grover.Tradeoff.Boundary8 Q1Grover.Tradeoff.Boundary9
```

失败、超时保留，不得推断下界。其他环境与[扩展预筛协议](extension-protocol.md)一致。只有覆盖性定理、两份正解和排除证书均经 Lean 核验，且相应公理检查通过，才列为形式证明。
