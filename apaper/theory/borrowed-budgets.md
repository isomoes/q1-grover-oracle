# 固定 CNOT 门数时，四层电路需要多少借用位？

2026-12-18。沿用[四层模型](borrowed-normal-form.md#1-模型与结论)：固定线号，全连接，每层是有向匹配，可为空。所有借用线的输入任意，整个作用必须为 $\operatorname{diag}(M,I_b)$。四层和总门数都按**上限**计。所有结论都允许跨块连门，也允许借用线相互作用。

## 1. 精确门槛

记 $\mathcal C_{b,g}(n)$ 为用 n 根数据线、b 根借用线、至多四层、至多 g 个 CNOT 可实现的矩阵集合。允许闲置借用线，故该集合随 b 单调增加。对某个 b 可行的 M，定义

$$
k_g(M)=\min\{b:M\in\mathcal C_{b,g}(n)\},\qquad
W(n,g)=\max_{M\in\bigcup_b\mathcal C_{b,g}(n)} k_g(M).
$$

恒等矩阵保证最大值的范围非空。$k_*(M)$ 表示不限门数时的最小四层借用宽度；有 $k_*(M)\le k_g(M)$。以下不假定二者总相等；[逐矩阵问题](borrowed-tradeoff.md)单独讨论。记 $w(n)$ 为[不限制门数的最坏宽度](borrowed-width.md#精确公式)：通常为 $\lfloor n/3\rfloor$，当 $n=3,6$ 或 $n\equiv1\pmod3$ 时减一，最低为零。

**定理。** 对任意 $n,g\ge0$ 和整数 $k\ge1$，增加第 k 根借用位能严格扩大可行集合，当且仅当

$$
\mathcal C_{k-1,g}(n)\subsetneq\mathcal C_{k,g}(n)
\quad\Longleftrightarrow\quad
k\le w(n)\ \text{且}\ 2g\ge n+h_k,\qquad
h_k=\begin{cases}
18&k=1,\\
29&k=2,\\
13k&k\ge3 .
\end{cases}
$$

由每一级的判据可求最坏宽度。令 $e=2g-n$，则

$$
W(n,g)=
\begin{cases}
0 & e<18,\\
\min\{w(n),1\} & 18\le e<29,\\
\min\{w(n),\lfloor e/13\rfloor\} & e\ge29.
\end{cases}
$$

逐级判据还保证没有跳级：每个 $0\le k\le W(n,g)$ 都能成为一个矩阵的 $k_g(M)$。这点不能单从最大值公式推出。任一可行实现都能改写到 $\min\{b,W(n,g)\}$ 根借用位以内且仍满足 g；将这个对所有矩阵统一的上界再减一，在 $W(n,g)>0$ 时必有反例。若 g 选为输入门表的实际门数，改写就不增门数。

更强地，对每对固定的 $n,1\le k\le w(n)$，有**同一个**矩阵 $M_{n,k}$ 对所有 $b,g$ 满足

$$
\begin{aligned}
d_b(M_{n,k})&=\begin{cases}5&b<k,\\4&b\ge k,\end{cases}\\
M_{n,k}\in\mathcal C_{b,g}(n)
&\Longleftrightarrow b\ge k\ \text{且}\ g\ge \left\lceil\frac{n+h_k}{2}\right\rceil .
\end{aligned}
$$

所以第 k 级首次能增加的目标，甚至可以选成给较窄电路任意门数也无法在四层实现的目标。不同级别可以使用不同矩阵。下表每格是第 k 根的首次门数，横线表示该级不存在。

| n | $w(n)$ | $k=1$ | 2 | 3 | 4 | 5 |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0 | — | — | — | — | — |
| 5 | 1 | 12 | — | — | — | — |
| 6 | 1 | 12 | — | — | — | — |
| 8 | 2 | 13 | 19 | — | — | — |
| 9 | 3 | 14 | 19 | 24 | — | — |
| 10 | 2 | 14 | 20 | — | — | — |
| 12 | 4 | 15 | 21 | 26 | 32 | — |
| 15 | 5 | 17 | 22 | 27 | 34 | 40 |

例如 n=9 时，18 门以内所有四层解都可以只用一根借用位；19 门时出现必须借两根的目标。24 门以前无需第三根。n=10 时即使不限制门数也无需第三根，见[余数为一的障碍](borrowed-width.md#上界及余数为一的障碍)。

## 2. 保持门数时的上界

### 不依赖门数的饱和点

由[正规形及其逆构造](borrowed-normal-form.md#3-四层正规形及其逆构造)，原实现可写成数据门 $L,U,V,R$ 与两组额外直连门 $A,B$。设普通数据门总数为 d，中继数为 t。把每条中继视为一门时总数 $c=d+t$，展开费 $G=d+4t=c+3t$ 不超过输入门数。先固定 c 和数据作用，允许重选全部六组匹配，令 t 最少。于是所有保持 c 的减中继改写都不可能。

按[小宽度证明第 2 节](borrowed-low-width.md#2-必忙位置与重叠恒等式)的记号，X、Y 是中继分别在 U、V 忙的端点，P、Q 是其在对应层的伙伴。X、Y、P 两两不交，各有 t 个元素，故 $3t\le n$。U、V 各有至少 t 门。L 必须占用 $Y\cup P$，否则直连门或其 U 伙伴门可移到 L，使 t 减少；R 对称。故 L、R 各有至少 t 门。加上展开中继的 $4t$ 门，得到 $8t\le G$。

若 $t\le w(n)$，已满足宽度要求。若 $t>w(n)$，按宽度公式只可能有 $n=3,6$ 或 $n=3t+1$，且 $w(n)=t-1$。不限门数的宽度定理另给一份用至多 $w(n)$ 根的实现。它共有至多 $4t$ 根线，四个匹配至多 $8t$ 门，仍满足原预算。于是

$$
k_g(M)\le \min\{w(n),\lfloor g/8\rfloor\}.
$$

取达到 $w(n)$ 的矩阵并给足门数，证明对所有 g 同时适用的最少统一预算就是 $w(n)$。特别地，**任意** $n=3k$ 且 $k_*(M)=k$ 的矩阵，其四层最小门数在每个 $b\ge k$ 都为 $8k$：下界如上，上界是 $4k$ 根线的匹配容量。所有 $k\ge3$ 均有此类矩阵。

### 固定 g 后的必要重叠

现在取 $k=k_g(M)>0$，从一份借 k 根、至多 g 门的实现出发。正规形一定恰有 k 条中继，否则重展开就能少借。任何合法替换，只要同作用、展开费不超过当前 G，就不能减少中继。这个条件也排除了前一段固定 c 的替换。具体地，若 $t'=t-1$，则 $G'=c'+3t'\le G=c+3t$ 等价于 $c'\le c+3$。按普通数据门单独计数，同一条件为 $d'\le d+4$，因为 $G=d+4t$。

记 $S_H$ 为数据匹配 H 覆盖的端点，$T=S_U\cup S_V$。伙伴 P 在 V 必忙，否则该 U 门可移入 V，直连门可并入 U；对 Q 同理。若有数据线不在四个 $S_H$ 的并集中，它也不在中继端点中，可代替一根借用线且逐点归还。这会减少一根借用线，矛盾。依次并入 U、V、L、R，记录重复占用：

$$
\begin{aligned}
\Omega={}&|S_U\cap S_V|+|S_L\cap T|+|S_R\cap T|
           +|(S_L\cap S_R)\setminus T|,\\
2g&\ge 2G=n+8k+\Omega .
\end{aligned}
$$

前三项分别含 $P,Y\cup P,X\cup Q$，所以 $\Omega\ge5k$，得到 $n+13k\le2g$。当 k 很小时，很多按此计数看似可用的匹配仍然能减线：

- **一根。** 同一条中继的两个伙伴必须不同，故中层交叠至少 2。左侧必忙的两点不能互配，且它们的伙伴也必须在 T 中；左侧交叠至少 4，右侧同样至少 4。故 $\Omega\ge10$，即 $2g\ge n+18$。
- **两根。** 伙伴集合不同时，跨层换门规则给 $\Omega\ge15$。集合相同时，若两侧必忙的四点都只在内部配对，便得到一个封闭六线子电路，在原门数内可将两条中继减少到至多一条。否则一侧至少有两个外接点，产生两次额外交叠；若不再多一次交叠，外接点的中层门可移至对面外层，再消去一条中继。故 $\Omega\ge13$，即 $2g\ge n+29$。

上述局部替换的门方向、所需空位、余门保持及计数见[完整证明](borrowed-low-width.md)。这给出 $n+h_{k_g(M)}\le 2g$。因 $h_k$ 在正整数上递增，若只知道 $k_g(M)\ge k>0$，仍有 $n+h_k\le2g$。$k_g(M)=0$ 时无需任何正门数条件。

## 3. 每一级都能取等

将[可组合的块](borrowed-width.md#不限制外部电路的充分条件)连同其门数上界一起记录为 $(n,k,G)$。假设整个电路的**最终作用**关于该块及其余线分块对角，四层中间门可以任意跨块。每个这样的实现都强制 k 条不同的外线，这些外线在首层与该块相连，且整个作用在每条外线上对应的行和列均为单位行和单位列。各块自身均没有这种独立恒等坐标。因此一块不能取另一块的数据线；首层的匹配性又禁止两个块取同一外线。上界把各块门表并排即可，门数至多相加。

| 必要借用数 | 已核验的基本块 $(n,k,G)$ | 证据 |
|---|---|---|
| 1 | $(5,1,12),(6,1,12)$ | [五、六线证书](../result/2026-12-18-borrowed-profile/README.md)与每层至多三门 |
| 2 | $(8,2,19),(9,2,19)$ | [两份 19 门证书](../result/2026-12-18-borrowed-pair/README.md)，九线需检查多对首尾匹配 |
| 3、4、5 | $(9,3,24),(12,4,32),(15,5,40)$ | [循环块证书](../result/2026-12-18-borrowed-profile/README.md)与匹配容量 |
| 0 | $(2,0,1),(3,0,2)$ | 二线 CNOT 或三线两门链；均没有独立恒等线 |

对 $k=1$，所有 $n\ge5$ 可取与 n 同奇偶的五线或六线块，再补二线块，门数 $12+(n-5)/2$ 或 $12+(n-6)/2$，恰为 $\lceil(n+18)/2\rceil$。对 $k=2$，所有 $n\ge8$ 用相同方法从八、九线块出发，得到 $\lceil(n+29)/2\rceil$。早期八、九线各有 20 门构造，足以证明宽度下界；证明精确门槛要用这里的 19 门构造。

对 $k\ge3$，先将 k 写为 3、4、5 的非负整数组合，得到 $(3k,k,8k)$。余宽 $s=n-3k$ 只能为 0 或至少 2：$s=1$ 会使 $w(n)<k$。偶数余宽全用二线块，奇数余宽先取一个三线块。门数合计

$$
8k+\lceil s/2\rceil=\lceil(n+13k)/2\rceil .
$$

同一构造在不限门数时也需要 k 根。故任何能实现它的 g 都满足第 2 节下界，证得精确门数。对所有 $k\le W(n,g)$ 逐个应用，零级取恒等，即得全部级别和严格扩张条件。三层实现会推出零借用的四层实现；[四层消去](borrowed-normal-form.md#4-只加一层的消去算法)又给出五层上界。于是每一正级都有第 1 节的深度跃迁。

## 4. 同一矩阵的门数差

任何满足预算 g 的四层实现提取出 r 条中继，重展开仍满足 g，故 $r\ge k_g(M)$。全部消去后的纯数据五层门数至多 $g-3r$。记 $g_b(t,M)$ 为对应宽度和深度上限下的最少门数；若 $G=g_b(4,M)$ 有限，则

$$
G\ \ge\ g_0(5,M)+3k_G(M)\ \ge\ g_0(5,M)+3k_*(M).
$$

五线[第 7 类代表](Q1Grover/BorrowedPenalty.lean)的行掩码为 `(12,31,26,28,24)`。它的 $k_*=k_{12}=1$，纯数据五层最少 9 门，四层任意 $b\ge1$ 都最少 12 门。[初筛例](borrowed-normal-form.md#7-五线紧例)为 8 对 12。**每个 k 都能取等。** 第 7 类的 k 份直和在四层恰需至少 k 根借用线和 $12k$ 门。放宽至五层，即使允许任意数量借用线和任意跨块门，仍恰需 $9k$ 门。前者用[四层直和分配](borrowed-factorization.md#6-联合预算与全部最优表)，后者用[每块至少 18 个门端点](borrowed-penalty.md#结论与计费)。

还有一种比较：两边都能在四层实现，只增加借用宽度，能否省门？[首次预算定理](borrowed-tradeoff.md)给出 $n\ge8$ 时的最小分离预算 $\lceil(n+20)/2\rceil$。它与第 1 节的可行集合门槛相差一门（取 $k=1$）。例如八线的两种门槛分别是 14 与 13 门。前者要求较窄一侧已有某份四层解，后者允许较窄一侧完全不可行。

## 5. 证明与实现定位

用[受限重建](README.md#build)中的 `Q1GroverTest.Borrowed` 及扩展入口；下列声明位于 `Q1Grover.Borrowed`。见[总审计](../result/2026-12-18-borrowed-audit/README.md)。

| 内容 | Lean 文件与声明 |
|---|---|
| 同一门数上限、跨环境打包、五层省门 | [Ambient.FourCost、pack_cost](Q1Grover/BorrowedAmbient.lean)，[Ambient.FourCost.eliminate_at_cap](Q1Grover/BorrowedDeadline.lean) |
| 精确宽度不增门数、饱和时的 $8k$ 门 | [four_gate_profile](Q1Grover/BorrowedGateBound.lean)，[universal_gate_budget、saturated_cost、saturated_family](Q1Grover/BorrowedBudgets.lean) |
| 覆盖下界、$k\ge3$ 的取等族 | [Ambient.FourCost.coverage](Q1Grover/BorrowedCoverage.lean)，[Combine.CostBlock.add](Q1Grover/BorrowedPaddingCost.lean)，[padded_family](Q1Grover/BorrowedPadding.lean)，[joint_family](Q1Grover/BorrowedJoint.lean) |
| 前两级必要性和充分性 | [first_family、first_step](Q1Grover/BorrowedFirstStep.lean)，[Pair8.block](Q1Grover/BorrowedPair8.lean)，[Pair9.block](Q1Grover/BorrowedPair9.lean)，[second_family、second_step](Q1Grover/BorrowedSecondStep.lean) |
| 所有 n、g 的完整结果 | [le_capWidth、Ambient.FourCost.at_cap、cap_family、cap_threshold、cap_step、cap_universal、cap_jump](Q1Grover/BorrowedCap.lean)及[公理审计与边界例](Q1GroverTest/BorrowedCap.lean) |
| 同一目标的全部深度期限与四层门数 | [Minimum.family](Q1Grover/Minimum/Separation.lean) 在同一存在量词下给出两个判据。 |
| 每个 k 的门差取等 | [Sharp.penalty](Q1Grover/BorrowedPenalty.lean)、[Sharp.Penalty.sharp](Q1Grover/Penalty/Sharpness.lean) |
| 四层已可行仍能省门 | [Tradeoff.first、exact_minimum](Q1Grover/Tradeoff/First.lean)；取等族的[全期限公式](borrowed-projection.md) |

[程序](../code/README.md#all-to-all-cnot)可直接计算 $W(n,g)$、首次门槛、生成取等门表，或对已有门表做线性时间改写。先用 [budget](../result/2026-12-18-borrowed-budget/README.md) 保证 $k\le\min\{w(n),\lfloor\max(0,e)/13\rfloor\}$。它只在 $13\le e<18$ 或 $26\le e<29$ 可能比精确统一界多一根；分别执行一次一根降到零、两根降到至多一根的局部变换即可。程序保留从原输入直接消去得到的纯数据表。该五层表的中间层门数不能按最终四层输出的借用数来读。

[实现核查](../result/2026-12-18-borrowed-cap/README.md)给出旧程序已满足统一界、但个别矩阵仍有更窄解的例子。Lean 核验的是存在性、必要性和这些界的精确性，未核验 Python 源码或给出任意矩阵的最优化算法。
