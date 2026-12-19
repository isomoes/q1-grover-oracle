# 具体证书的选择与核验

2026-12-18 UTC，[预筛](screen-01/workspace.jsonl)与独立重放完成后、生成证书前。按[协议](certificate-protocol.md)第 3 项，选择分片 18：8、9 线按首层条件枚举的尾层数之和为 $94+638=732$，在五个目标中最小。两边预筛在第二轮伙伴追踪已排除费用不足。使用 [`Middle.lean`](../../theory/Q1Grover/Tradeoff/Middle.lean) 的参数 `d=1`，即先在本位相遇，再追踪伙伴及伙伴的伙伴。排除判据只要求真实实现全部通过；同位引用等多余分支若不能被排除，最多使证明失败。每根线的内层费用下界为零、一或二个端点。`Whole.lean` 证明相同输入输出矩阵的可行作用相同，并把严格归还坐标也纳入全宽双标签。两份正解各自给出存在命题，后续用 `same_matrix` 合并。

仓库根执行，`n=8,9` 各一份。用新文件保存输出，诊断和退出码单列：

```bash
PYTHONPATH=apaper/code/borrowed_depth timeout 180 python3 -B apaper/code/borrowed_depth/tradeoff/emit.py 18 "$n" 1
```

首次生成和独立解包生成的输出须逐字节一致。生成文件放 `apaper/theory/Q1Grover/Tradeoff/Register{8,9}.lean`，切换 `apaper/theory/`，`timeout 3600 lake build Q1Grover.Tradeoff.Register8 Q1Grover.Tradeoff.Register9`。若有计算量或覆盖问题，保存失败，再补充方案。合并、最小性和公理核验另归档。以编译和公理核验判断结论，无随机数，其他环境和控制同预筛。
