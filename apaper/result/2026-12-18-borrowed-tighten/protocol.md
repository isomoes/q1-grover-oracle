# 2026-12-18：四层宽度收紧的实现核对协议

问题：在全连接、固定线号、纯 CNOT、每层端点互异且借用输入任意的模型中，`apaper/code/borrowed_depth/tighten.py` 能否在原 `normalize` 基础上满足 `BorrowedWorst.lean` 的 `worst`，保持完整线性作用且不增加门数？依据 `borrowed-normal-form.md`、`BorrowedResidueMoves.lean`、`BorrowedResidueIdle.lean` 和 `borrowed-six.md` §§1–3。六线两中继必须至少删掉一条；七线若有全程闲线，可用其任意初值作中继。只检验实现，不核验 Lean、证明最小值或测量耗时。

仓库根目录，Python 3 标准库，无随机数。依次用 `timeout 600 python3 -B -m apaper.code.borrowed_depth.check_tighten MODE`，每轮单独保存 stdout、stderr、退出码。执行前快照源文件并记录输入哈希。非零、超时或断言失败即停，保留失败轮；修复后另存新尝试。

1. `control`：先测空表、单门、非法匹配、非法归还及参数；核对 0…15 的界、旧程序未超界的输出，以及 `borrowed-profile/profiles.jsonl` 六个非对照块（5,6,8,9,12,15）给定矩阵和达到的宽度。
2. `six`：固定有序端点 x=(0,1), y=(2,3)，U 伙伴=(4,5)，借用=(6,7)，枚举 AA/AB/BA/BB、V 伙伴两排列及两端各四条可用线上的所有有向部分匹配（各 25 种），共 5000 表。覆盖六线压缩后两中继正规形至重标和层内次序；不枚举所有原始门表。外层都满的 1152 表要求零借用。另核对 `borrowed-width/six-resynthesis.jsonl` 的 144 份证书与 AA 交换伙伴满匹配族的矩阵多重集。
3. `residue`：n=3r+1，r=2…64，构造 A/B 正反序外层空位、伙伴外移、伙伴跨中层、全程闲线代表，检查预期移门或替换和连续编号。伙伴跨中层时两个方向同时有解，按程序优先级检查；另测混合类型与非连续输入借用编号。

主判据为全部精确通过。用独立基向量逐列作用（含借用列）检查块对角和两个输出补恒等后的相等性；逐层核对匹配、线号、深度、门数、不可变格式。`.four` 借用数 ≤ min(b,w(n))；`.data` 与 `.relays` 等于原结果，五层中间门数受旧界约束。错误搬移即使也省一根线，列差仍判失败。输出各组计数与代表宽度；通过才在上述覆盖范围内接受实现。
