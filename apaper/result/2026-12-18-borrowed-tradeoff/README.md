# 同一矩阵、同一四层期限：借一根线能否减少 CNOT？

2026-12-18 UTC（会话日期 12 月 19 日）。[问题与容量界](../../theory/borrowed-tradeoff.md) · [研究选型](../../synthesis/component-choice-2026-12-18.md) · [代码](../../code/borrowed_depth/tradeoff/)。

**可以。** [全规模定理](../../theory/borrowed-tradeoff.md#5-所有规模及副本)给出首次规模为 8，规模 $n\ge8$ 的最低分离预算为 $\lceil(n+20)/2\rceil$。固定目标后，程序完整计数得到以下最小非空门数桶。每个目标都有纯数据四层解，故不限门数时最少借用数为 0；把预算定为表中较小的门数时，最少借用数为 1。单例的存在性只需要纯数据下界和两边的可行门表。全规模首次性另用七点封闭支撑与四层直和替换。

| 数据线与目标 | 纯数据：总宽 / 门数 | 借一根：总宽 / 门数 | 最优门表数（纯 / 借） | 原始证据 |
|---|---:|---:|---:|---|
| 8，探索返回的五个目标 | 8 / 16 | 9 / 15 | 各 1 / 依次 1、1、1、2、2 | [独立枚举](independent/README.md) |
| 8，14 门补查命中 | 8 / 15 | 9 / 14 | 1 / 1 | [双宽直方图](fourteen/both.out) |
| 9，在补查目标上增加一个数据位 | 9 / 16 | 10 / 15 | 1 / 3 | [构造及直方图](nine_data/first/raw.out) |

固定线号、全连接、无相位 GF(2) CNOT，四个有序时隙允许空层，每层为端点互异的有向匹配，层内次序不计。行掩码低位对应线 0；纯数据作用是 `Mx`，借线作用必须对每个 `(x,b)` 输出 `(Mx,b)`，无其他辅助位。只比较相同数据作用与期限下两种寄存器的总门数。这里是独立线性组件实验，不计布线、物理时延、密码电路或完整搜索代价。

## 探索、失败与停止

[事前协议](protocol.md)依据理论页的七线及以下容量排除，先查八线单中继候选，预算 13、14、15。按中间两层、左端及右端规模分组，`serial mod 32` 指定分片；纯数据求解允许任意四个匹配。先查 16 门，首解超预算时再查预算内可行性。有疑似分离即停。首个样本 `first` 仅在相应分片首次遇到一个中间层代表时写出。

两轮[工作区](attempt-01/workspace/)和[解包重放](attempt-01/replay/)的控制均退出 0，含有无闲位的例子、0–4 线逐层扩展和少一门对照。可达数为 1、1、6、142、13134，见[控制原始输出](attempt-01/workspace/control.jsonl)。限时分别为控制 300 秒、每分片 1800 秒、汇总 120 秒。实际两次驱动均退出 **1**，各有 27 个分片退出 **124**，未运行汇总；见[首轮诊断](attempt-01/workspace.stderr)和[重放诊断](attempt-01/replay.stderr)。余下五片均退出 0，末行 `complete=false`：

| 分片 | [原始目录](attempt-01/workspace/)中的 candidate.serial | processed（含命中组） |
|---|---:|---:|
| [09](attempt-01/workspace/part-09.jsonl) | 13769 | 431 |
| [18](attempt-01/workspace/part-18.jsonl) | 7378 | 231 |
| [21](attempt-01/workspace/part-21.jsonl) | 9973 | 312 |
| [23](attempt-01/workspace/part-23.jsonl) | 8375 | 262 |
| [25](attempt-01/workspace/part-25.jsonl) | 10265 | 321 |

控制与五片逐字节一致；27 个超时分片的首轮输出分别是重放输出的严格前缀。两轮共各有 1101、1539 行 `first`。超时输出未达到原协议的全文一致要求，只核对已记录的共同前缀。`first` 行数不能换算为已搜索的表数。**无一分片完成全遍历**，不能据此估计命中率、排除其余目标或断言 13 门无解。

## 命中后的复核与证书

以下为看到探索结果后分轮追加的检查。各轮协议、输入和原始结果分别保留。

1. [独立程序](independent/README.md)固定五个矩阵，脱离候选形状枚举全宽首尾匹配并补全中间层。0–4 线用直接枚举对照完整直方图；两轮控制与主任务均退出 0。例：[18 的两行](independent/attempt-01/logs/18.out)分别为 `hist={"16":1}` 和 `{"15":1,"16":3}`，故最少门数为 16、15。解包重放使用相同源码，检验可重复性。独立性的来源是相对探索求解器另写的计数算法。
2. [预筛协议](certificate-protocol.md)和[输出](screen-01/workspace.jsonl)：恒等、单门、相邻抵消的端点下界为 0、2、0。五例中分片 18 的两宽 `pairs` 和最小（94 + 638），第二轮伙伴追踪 `lower[2]` 为 32、30 个端点，一门占两个端点。此处的 `pairs` 已经过局部约束，口径不同于独立枚举的全宽分母。[生成协议](emit-protocol.md)据此选 `accepts 1`。[Register8](emit-01/workspace-8.lean) 和 [Register9](emit-01/workspace-9.lean) 各给 `upper`、`optimal`，数据宽均为 8；[构建日志](emit-01/build.log)显示两目标成功，退出 0。
3. [14 门补查](fourteen/README.md)在指定 G=14 生成器内完成 255824 个表代表的分类，`≤14 / 15 / 16 / 不可达` 依次为 254407 / 1 / 0 / 1416，见[末行](fourteen/a1/search.out)。只对命中另做双宽完整计数，未逐项独立复查不可达桶。表代表可能重复给出同一矩阵。[九数据线实验](nine_data/README.md)的原目标行是 `[81,27,141,55,80,47,64,128]`，追加数据行 `384`。纯表末层加 `7→8`，借表把借用线 8 改为 9，首层加 `7→8`。复用独立计数器，重新允许任意匹配。两项主实验退出 0。
4. [扩展协议](extension-protocol.md)先用分片 18 重现筛选与生成常量。[扩展预筛](extend-01/workspace.jsonl)按八纯、八借、九纯、九借得到 1010、6697、4726、49540 对，`lower[1]` 为 30、28、32、30。[边界协议](boundary-protocol.md)仅为纯数据一侧生成费用下界，取 `accepts 0`。[Boundary8](boundary-01/workspace-8.lean) 和 [Boundary9](boundary-01/workspace-9.lean) 的编号指数据宽；`plain`、`borrow`、`witness` 给两种上界及同矩阵见证，`optimal` 仅针对零借用。四轮 Python 预筛或生成均退出 0，解包重放逐字节一致。

## 中断与分批重建

**原轮中断。** [原构建日志](boundary-01/build.log)只有八线成功一行，缺总退出码，重启后也没有九线完成产物。期间的首次根审计因此退出 1；它的退出码不能代填构建退出码。没有找到能确定上次机器卡死原因的 OOM 记录。保留原输入和输出，停用原来的整份内核判定。

**受限试验。** [资源协议](partition-protocol.md)要求独占用户服务、整组限制、禁交换、预留至少一半主机内存、检查祖先组余量。[位置划分](partition-01/plan/stdout)和[联合相容性](partition-01/coupled/stdout)用于选择方法。首次[区间试验](batch-protocol.md)只查八线前八份完整首层，仍需构造整个首层列表。[峰值 3,224,465,408 字节，`high 491`](partition-01/probe8/resources)；当时命令退出 0，按协议停止，未做九线样本。新版入口会直接拒绝非零回收计数。

**正式证书。** 改为[先填局部表](prefix-protocol.md)，选择一门时同时保留两个端点，再补全剩余匹配。保留原判据和全部首尾对。对照独立生成的逐端口匹配、正解和费用后，按[分批规则](emit-prefix-protocol.md)生成：每批至多 24 份局部表，且 `2 × 首层数 + 首尾对数 ≤ 120`。工作区和解包后生成文本逐字节相同。断言各批覆盖且相邻，最终尾表为空，证明见 [Prefix](../../theory/Q1Grover/Tradeoff/Prefix.lean)、[Intervals](../../theory/Q1Grover/Tradeoff/Intervals.lean)。每批单独 `decide +kernel`，关闭异步 elaboration。

| 数据线 | 前缀位置 | 局部表 / 完整首层 / 首尾对 | 批数 | 首次分批构建服务用时 | 整组 `memory.peak`，字节 |
|---:|---|---:|---:|---:|---:|
| 8 | 5,6 | 50 / 275 / 1,010 | 16 | [54.240 s](boundary-02/build-8/systemd.log) | [1,091,854,336](boundary-02/build-8/resources) |
| 9 | 8,5,0,6 | 482 / 747 / 4,726 | 62 | [207.220 s](boundary-02/build-9/systemd.log) | [1,436,479,488](boundary-02/build-9/resources) |

两次分别构建一份证书，硬限 6144 MiB、回收阈值 4608 MiB、3600 秒，退出 0，诊断空，未发生回收或 OOM。`systemd.log` 仅用于服务时长，内存以 `resources` 为准。测量含缓存影响。分批构建和[八入口联合复核](../2026-12-18-borrowed-audit/README.md)分开记录。

**下界与延伸。** 八、九线纯数据门数下界取 15、16。借线侧的 14、15 门已知可行；再降会违反 [Gap.lower](../../theory/Q1Grover/Tradeoff/Lower.lean)。[First.lean](../../theory/Q1Grover/Tradeoff/First.lean) 组合首次性、逐宽门槛和每两线一门的推广；[投影复核](../2026-12-18-borrowed-projection/README.md)给出五层起的 11、12 门和多份推广。没有把探索超时当作 13 门的排除证据。

预筛用于选证书。下文的只读核查按位并行模拟全部输入，以 `y_i = parity(mask_i & x)` 独立比对，逐门换向核对逆转置，并检查借位的恒等方程。它还核对冻结输入摘要、归档源码、两轮输出、生成常量与[项目中的证书](../../theory/Q1Grover/Tradeoff/)。理论笔记的测前版本见[探索快照](attempt-01/source.tar.gz)。重放正解只验证上界；程序直方图的完备性依赖对应算法。构建日志与源码一致性检查不代替 Lean 内核或公理审计。形式结论以[理论页](../../theory/borrowed-tradeoff.md)及另行核验的实际声明为准；本记录不从计数推出任意借用宽度的一般下界。

## 复现

基线 `19764c33fc408c009acd6d61750d634164249dce` 加每轮快照，Linux x86_64，CPython 3.12.3 标准库，无随机数。14 门主搜索另用 Zig 0.13.0 编译 C++，安装、预算和命令见其子记录。仓库根只读检查：

```bash
set -eu
C=$PWD/apaper/code/borrowed_depth
v=$C/verification/limited.sh
t=$(mktemp -d)
bash "$v" "$t/trade" 180 512 python3 -EB "$C/tradeoff/audit.py"
bash "$v" "$t/independent" 180 512 python3 -EB "$C/tradeoff/independent/audit.py"
bash "$v" "$t/fourteen" 1200 1024 python3 -EB "$C/tradeoff/fourteen/audit.py" a1 replay
(
  cd apaper/result/2026-12-18-borrowed-tradeoff/nine_data/first
  bash "$v" "$t/nine" 180 512 python3 -EB "$C/tradeoff/nine_data/audit.py"
)
```

第一项核对历史中断状态、新版分批构建、字节和计数，不重跑搜索、子审计器、生成器或 Lean。第三项另行复算命中与生成器分母。也可用[串行检查入口](../../code/borrowed_depth/verification/controls.sh)复核全部四项及其他控制。

活动入口只默认运行控制。下面在仓库根先检查控制，再重新生成分批证书。新目录名不可复用，不执行归档中的并行驱动或 `boundary-01` 的旧判定。

```bash
set -eu
C=apaper/code/borrowed_depth
t=$(mktemp -d)
bash "$C/tradeoff/run.sh" "$t/control"
for n in 8 9; do
  bash "$C/verification/limited.sh" "$t/emit-$n" 180 512 env "PYTHONPATH=$C" \
    python3 -B "$C/tradeoff/emit_prefix.py" "$n"
  test ! -s "$t/emit-$n/stderr"
  cmp "$t/emit-$n/stdout" "apaper/theory/Q1Grover/Tradeoff/Boundary$n.lean"
done
```

要核对某个已知命中，使用[独立固定目标重放](independent/README.md#复算与范围)。要编译证明，按[受限重建](../../theory/README.md#build)逐模块执行，构建器会核对分批版证书摘要。
