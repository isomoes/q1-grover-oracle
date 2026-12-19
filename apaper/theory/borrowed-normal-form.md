# 全连接 CNOT：借用位首次能省深度的精确界

2026-12-18。本页接续[筛选前的问题与单中继推导](borrowed-depth.md)。最初只问一根借用位能否省一层。[筛选](../result/2026-12-18-borrowed-depth/README.md)找到严格实例后，这里允许任意数量的借用位，并允许它们互相作用。

## 1. 模型与结论

固定 n 根数据线和 b 根借用线。全连接，只允许 CNOT；一层是任意有向匹配，即每根线在该层至多参加一门。层可以为空。记 $d_b(M)$ 为实现

$$
(x,y)\longmapsto(Mx,y),\qquad M\in GL(n,2)
$$

的最少层数。所有输入位都自由，输出不允许免费置换。只允许上述无相位的置换门，故等式在全部基标签上成立，就在基向量的任意线性组合及带外部参考系的输入上成立。借用位无需初始化，也不能留下输入相关的相位或纠缠。每一层按一单位计；不计门时延、路由或器件误差。

**深度定理。** 对任意 $n,M,b$：

1. 对任意一份至多三层的合法实现，逐层删除触及借用线的所有门，数据作用不变。对最短实现应用此结论，得到 $d_b(M)\le3\Rightarrow d_0(M)=d_b(M)$。不能对同一矩阵任意深度的实现都这样删门：单门 $i\to j$ 也可用第 3 节的四门中继实现，删完后只剩恒等。
2. 若 $d_b(M)\le4$，则 $d_0(M)\le5$。第四层首次可能出现严格优势，最多一层。下文的五数据线实例达到该界。

**宽度推论。** 深度上限为 4 时，第 5 节先给出一个简单界：每份实现都能在不增加 CNOT 数的条件下，改成至多使用 $\min(b,\lfloor n/3\rfloor)$ 根借用线的四层实现。消去至五层时，新增中间层至多需要这么多门。若 $n\le4$，甚至可完全在四层内消去。因而首次分离的最小数据宽度是 5。[并排五线块](borrowed-direct-sum.md)给出 $n=5k$ 时恰好需要 k 根借用线的例子，允许跨块连门。

**精确资源界。** [后续宽度定理](borrowed-width.md)将四层的最坏借用宽度确定为 $w(n)$：从 $\lfloor n/3\rfloor$ 出发，若 $n=3,6$ 或 $n\equiv1\pmod3$ 则减一，最低为零。再固定总门数 g，第 k 根借用线严格扩大四层可行集合，当且仅当 $1\le k\le w(n)$ 且 $2g\ge n+h_k$，其中 $h_1=18,h_2=29,h_k=13k$（$k\ge3$）。见[联合预算证明](borrowed-budgets.md)。这两个精确界均针对四层；下文五层输出的中间层大小单独计数。

**门数代价。** 写 $g_b(t,M)$ 为 b 根借用线、至多 t 层时的最少 CNOT 数。若 $d_b(M)=4<d_0(M)=5$，令 $k_*(M)$ 是四层所需的最少借用位数，则

$$
g_b(4,M)\ \ge\ g_0(5,M)+3k_*(M).
$$

所以在这个 5→4 的比较中，严格节省深度一定多付门数。任取 $g\ge g_b(4,M)$，右侧可把 $k_*(M)$ 换成[该上限下的必要借用数](borrowed-budgets.md#4-同一矩阵的门数差) $k_g(M)$；取 $g=g_b(4,M)$ 给出最强的这一形式的界。系数 3 有五线取等例。

## 2. 两次经过同一借用线的必要条件

按时间顺序写四层为 $L,U,V,R$，先删掉 $U,V$ 中完全相同的门对。它们在这两层中都不与别的门共享线路，且连做两次为恒等。这个预处理很重要：否则两层间一次发送、下一层立即取消也可能被错当成有用的中继。

**引理。** 假设第 1 层有 $i\to a$，第 2 层有 $a\to j$，其中 a 是借用线。则第 3 层必有 $i\to a$，第 4 层必有 $a\to j$。并且 i 在第 2 层不能是目标，j 在第 3 层不能是控制。

**证明。** 先只把借用线 a 设为 1，其余输入全为 0。第 1 层后非零支撑仍为 $\{a\}$，第 2 层后为 $\{a,j\}$。第 3 层若要消掉 j，必须再做 $a\to j$，已由预处理排除。因此第 3 层后 j 仍为 1。输出必须只有 a 非零；从输出倒退一层，产生 j 的唯一可能是第 4 层有 $a\to j$。这也说明第 3 层前后支撑均为 $\{a,j\}$。若 j 在这一层作控制，某个目标必被翻转，和支撑不变矛盾。

再令第 1 层后的各线值为 z。第一层可逆，因此 z 在**全部**坐标上自由取值。原输入 a 的值为 $z_a\oplus z_i$。第 2、4 层 a 均作控制，故第 3 层必须向 a 加上恰好 $z_i$ 才能恢复它。第 2 层后，每个坐标 k 或仍为 $z_k$，或为 $z_k\oplus z_\ell$（$\ell\ne k$）。唯一可能是坐标 i 未作目标，且第 3 层有 $i\to a$。证毕。

整个论证可反向使用，因为逆电路实现 $\operatorname{diag}(M^{-1},I_b)$。这里从未限制其他借用线参加哪些门。

## 3. 四层正规形及其逆构造

下表中 L、U、V、R 现在只表示各层中保留的数据门。引入两组**额外的直接门** A 和 B，各自为匹配，可以为空。每个额外门 $i\to j$ 对应一根独立借用线 a。

| 组别 | 第 1 层 | 第 2 层 | 第 3 层 | 第 4 层 | 数据门的限制 |
|---|---|---|---|---|---|
| A | i→a | a→j | i→a | a→j | i 在 L、V 空闲，不能是 U 的目标；j 在 U、R 空闲，不能是 V 的控制。 |
| B | a→j | i→a | a→j | i→a | i 在 U、R 空闲，不能是 V 的目标；j 在 L、V 空闲，不能是 U 的控制。 |

**充要条件。** $d_b(M)\le4$ 当且仅当存在上表所列的四组数据门和两组额外门，满足全部限制、$|A|+|B|\le b$、所有额外门的源集合 S 与靶集合 T 不交，并且以下按时间排列的**数据线**电路实现 M：

$$
L,\quad U,\quad A,\quad B,\quad V,\quad R.
$$

A、B 可共享源或共享靶。重合的一条门按两次计，等价于消去。每个额外门都和 U、V 及其余额外门交换，因为没有从一个门的目标到另一个门的控制的依赖。U、V 本身无需交换。

**必要性。** 把所有借用输入暂置零，只看前两层的数据输出。第 1 层中借用控制没有作用。第 2 层某个借用控制 a 若能影响数据线 j，第一层一定有数据线 i 向 a 复制。由引理得到 A 型。在数据线截面上，这个影响恰为 U 后补一个 $i\to j$：L 没有改 i，U 没有以 i 为目标。借用位之间的门在这两层不能贡献别的数据项。反向从借用输出全零处倒推两层，得到 B 型。两种计算在同一截面相等；反解后半段就得到所列的六组数据门。全电路的数据输出不依赖借用输入，故所求数据作用已确定。

同类额外门因各层为匹配而分别具有互异的源和互异的靶。同类源靶不交来自引理的非目标条件；跨类源靶不交来自第 2、3 层的匹配性。A、B 不会占同一根借用线，因为第 1 层中它们在此线的角色相反。因此总数不超过 b。

**充分性。** 按表逐项展开。共享源时 A 在奇数层用源、B 在偶数层用源；共享靶时相反。表中约束保证每层合法。对 A 的借用初值 y，第 2 层向 j 送 $y\oplus x_i$，第 3 层恢复 a，第 4 层向 j 送 y。期间 j 不作控制。对 B，第 1 层先送 y，第 2 层把 L 后的 i 加到 a，第 3 层送更新后的 a，第 4 层用同样的 i 恢复 a。第 2 层 j 不作控制。即使共享靶，各借用初值也逐个抵消；共享源时源没有中途更新。由此得到给定的数据作用和逐点归还。

## 4. 只加一层的消去算法

把所有 B 门放入 U、V 之间的新层。逐条看 A 中的 $i\to j$：

1. 若 i 也是 B 的源，把它并入 U。i 因 B 在 U 空闲，j 因 A 在 U 空闲。
2. 否则若 j 也是 B 的靶，把它并入 V。i 因 A 在 V 空闲，j 因 B 在 V 空闲。
3. 其余放入新层。两端均未被任何 B 门占用。

A 本身是匹配，故各层都合法。交换关系保证作用不变。这样得到五层，且首尾层就是原首尾层的数据门。若原深度至多为三，在末尾补空层，A、B 都不可能出现，得到直接删门的结论。中间相邻的共同门对可在数据线限制后再取消，故无需先改动原门表。更短的电路补的空层也保持为空。

**门数。** 每个有效中继在原电路中占用四次门操作：两种有向门各执行两次。不同中继占用的操作互不重叠。消去时每个中继换成一个直接门；其他触及借用线的门一并删除。令 $r=|A|+|B|$，原门数为 g，五层电路至多 $g-3r$ 门。由逆构造 $r\ge k_*(M)$，对四层最少门数的实现应用此式得到第 1 节的门数代价。

## 5. 保持四层时能压到多窄

第 4 节将所有中继改为直接门。若要保留四层，改在第 3 节的表示上反复做以下局部替换。每次减少额外门数，且不增加展开后的门数。

1. **共享端点。** 若 A、B 两门共享源，分别把 A 并入 U、把 B 并入 V；若共享靶，分别把 A 并入 V、把 B 并入 U。两端都可用。另一个端点即使还属于其他中继，也只会在其允许的层、以相同角色参加新门。两门完全相同可直接抵消。重复后所有额外门共同构成一个匹配。
2. **两个空位。** 若某个额外门的两端在 U 或 V 同时空闲，直接并入该层。余下各条 A 的源在 U 必作控制、靶在 V 必作目标，B 反之。
3. **中间层跨接。** 若有 A 的 $i\to j$、B 的 $p\to q$ 及 U 的 $i\to q$，就把 $i\to q$ 移至 V，将这两条额外门直接并入 U。两条额外门的端点不交，V 中 i、q 原本空闲，U 中 j、p 原本空闲。所移动的门与其经过的门交换。V 的跨接情形按时间反序做。替换只占用被移除的两条中继的端点。

设剩下 k 条中继。它们占 $2k$ 个不同端点。在 U 中，每个 A 的源或 B 的靶还占用一个数据伙伴。这 k 个伙伴互异，且都在 $S\cup T$ 之外：如果在其中，唯一可能是第 3 条规则的跨接。于是 $n\ge3k$。把余下中继按表展开即得所需宽度；也可把它们合成一层直接门，得到第 1 节的中间层门数界。

**同一份门表的两个输出。** 区分提取的中继数 r、局部压缩后的条数 k 与允许重选全部匹配的最小宽度 $k_*(M)$。它们满足

$$
k_*(M)\le k\le r\le b,\qquad 3k\le n.
$$

把每条中继按一门计，三条替换规则都不增加门数。因此从原来 g 门的实现出发，重新展开成四层至多用 $g-3(r-k)$ 门；同时消去全部借用位得到五层至多用 $g-3r$ 门，新增的中间层至多用 k 门。此处对整份实现一次消去全部借用位，不需要假设逐根消去后仍有四层实现。

**转换的复杂度。** 输入是已给出的四层门表。假定线号能放进一个机器字，按线号为每层记录角色和伙伴，初始化与提取中继用 $O(n+b)$ 时间和空间。先扫一遍共享源、再扫共享靶，因为规则只删中继，不会新增共享。此后中继端点两两不交。填空或移走跨接时，改动的线只属于刚移除的中继，余下中继端点处的门不变。因此依次扫描各中继及其中间层伙伴就够了，无需每次重扫全表。每次替换改常数个位置，合计仍为 $O(n+b)$。此分析针对从现成门表做变换；给定矩阵的四层判定、最小借用宽度和最少门数是另一些问题。

## 6. 为什么四根数据线还不够

由上面的计数，$n\le4$ 时至多剩一条中继。反转时间后不妨设为 A 的 $E:x\to y$，则 U 有 $P:x\to p$，V 有 $Q:q\to y$，p、q 在端点外。若 $p=q$，将 $P,E,Q$ 换成 $Q,P$ 即可：两边的结果都是 $p'=p+x,\ y'=y+p$，右端为进入 U 时的值。其余中间层门不碰这三根线，首尾层不变。这已经处理 $n\le3$。

余下只能是四线互异，U、V 各自只有 P、Q 一门。若 L 未用 y 或 R 未用 x，把 E 移到相应外层即可。若 L 配对 y、q，可把 P 并入 L，让 E 占 U；若 R 配对 x、p，对称地把 Q 并入 R，让 E 占 V。否则 L 配对 y、p，R 配对 x、q。记花括号为同时执行：

- L 为 $p\to y$ 时，四层取 $E,L,\{P,Q\},R$；
- R 为 $x\to q$ 时，四层取 $L,\{P,Q\},R,E$；
- 剩下 L 为 $y\to p$ 且 R 为 $q\to x$，只需 $P,\{L,R\},E$。按 $(x,y,p,q)$ 排列，前后输出同为 $(x+q,y+x+q,p+y+x,q)$。

所以四层内的严格分离至少要五根数据线。[不限定深度的最小性证明](borrowed-minimum.md)另行覆盖三、四线中无借用时需六层的目标，排除任意多借用线能将其降至五层的可能。对[纯线路置换](borrowed-permutation.md)，无论规模多大，严格借用都不能省层。

## 7. 五线紧例

从 0 编号，行、列依次为 0 到 4。按 bit i 对应第 i 列，下面的矩阵行掩码为 `(22,5,6,23,24)`。

$$
M=\begin{pmatrix}
0&1&1&0&1\\
1&0&1&0&0\\
0&1&1&0&0\\
1&1&1&0&1\\
0&0&0&1&1
\end{pmatrix}.
$$

| 时间位置 | 无辅助位 | 加一根借用位 a=5 |
|---|---|---|
| L | 1→2，3→4 | 1→2，3→4，0→5 |
| U | 0→3，2→4 | 0→3，2→4，5→1 |
| 插入层 | 0→1 | 无此层 |
| V | 2→1，4→3 | 2→1，4→3，0→5 |
| R | 3→0，2→4 | 3→0，2→4，5→1 |

这是 A 的单中继。左侧执行 L、U 后，线 2 为 $x_1+x_2$，线 3 为 $x_3+x_0$，线 4 为 $x_4+x_3+x_1+x_2$。加上中间一门后，V 得到线 1 为 $x_0+x_2$、线 3 为 $x_0+x_1+x_2+x_4$。R 完成矩阵的第 0、4 行。右侧的两次 $5\to1$ 合起来正好补上 $x_0$，而线 5 恢复。

**排除其他四层实现。** 五线单层含空层、20 个单门和 60 个双门匹配，共 81 种。枚举两层前缀和从 M 逆推的两层后缀，各有 $81^2$ 个有序组合。二者无交点，故不存在四层实现，详见[判定充要性](borrowed-depth.md#独立判定)。Python 直接查集合；Lean 使用[单独的行掩码判别函数 `side`](Q1Grover/BorrowedExample.lean)并在内核里核查它在两组组合上恒取相反的值。该函数只是一张可检验的证书，构造方式和对其他矩阵的值均不影响证明。结合第 4 节，得到 $d_0=5$，任意 $b\ge1$ 都有 $d_b=4$。左、右门表分别有 9、12 门；单凭门表不能推出门数最少。

**另行优化门数。** 上表展示中继替换的结构。初筛目标有一份 8 门的纯数据五层实现，按时间依次为

$$
\{0\to1\},\quad\{1\to2,3\to4\},\quad\{2\to3\},\quad
\{0\to2,4\to3\},\quad\{2\to1,3\to0\}.
$$

少于 8 门即使不限制深度也做不到：这样的门串可在距单位矩阵至多四门、距目标至多三门的位置切开。[判别函数](Q1Grover/BorrowedFiveCostCheck.lean)在这两个集合上取相反的值，内核逐项核查。四层借用任意 $b\ge1$ 时仍至少需要 12 门，见[首层及整块刚性](borrowed-direct-sum.md#lean-核验的直和范围)。

**门差取等是另一份矩阵。** [五线全量搜索](../result/2026-12-18-borrowed-depth/README.md#完整小宽度核查结果2026-12-18)得到 6,720 个分离矩阵，按重命名、求逆、转置分为 16 类。第 7 类代表 `(12,31,26,28,24)` 的纯数据五层最少 9 门、四层最少 12 门。前者的独立下界用两个四门邻域不相交，后者由五层消去及 12 门见证得到。[Lean 定理](Q1Grover/BorrowedPenalty.lean)核验这一个取等例；同样门差的 1,440 个矩阵是枚举统计。

## 8. 证明覆盖范围

按[受限重建](README.md#build)检查[四层模块和公理审计](Q1GroverTest/Borrowed.lean)。早期的 `Q1GroverTest.BorrowedDepth` 只检查深度消去和五线实例。以下声明位于 `Q1Grover.Borrowed`：

| 文件及声明 | 核查内容 |
|---|---|
| [BorrowedLayer](Q1Grover/BorrowedLayer.lean) `Layer.inv`、`Layer.cancel_common` | 匹配的逐线布尔作用、对合、相邻层共同门消去。 |
| [BorrowedTrace](Q1Grover/BorrowedTrace.lean) `protect`、`Protected.shape` | 从严格归还与数据独立性推出脉冲不变；在中间两层无共同门时证明第 2 节引理。 |
| [BorrowedReduction](Q1Grover/BorrowedReduction.lean) `extra`、`project`、`extra_free`、`no_cross` | 两组额外匹配的提取、正反半程截面相等、空闲和源靶条件。 |
| [BorrowedSchedule](Q1Grover/BorrowedSchedule.lean) `schedule` | 第 4 节的三种放置规则合法且作用相等。 |
| [BorrowedDepth](Q1Grover/BorrowedDepth.lean) `three_delete`、`four_to_five` | 对所有线集、数据子集及满足 `Restores`、`Independent` 的匹配电路给出完整等式。`Only` 禁止门触及借用位。 |
| [BorrowedExpansion](Q1Grover/BorrowedExpansion.lean) `Expansion.correct`、`normalize` | 正反中继的逆构造；任意实现可按提取出的中继重新展开，门取自原层的子集。 |
| [BorrowedCost](Q1Grover/BorrowedCost.lean) `relay_budget`、`four_to_five_cost` | 有限线集，按中间两层消去共同门后的 r 计费，$r\le b$，消去可省至少 $3r$ 门。 |
| [BorrowedAllocation](Q1Grover/BorrowedAllocation.lean) `Expansion.exists_iff`、`width`、`gate_count`、`four_and_five_cost` | 满足两行限制和源靶条件时，借用线分配存在当且仅当容量足够；同一个 r 适用于四层重展开和五层消去。 |
| [BorrowedWidthBase](Q1Grover/BorrowedWidthBase.lean)、[BorrowedWidthMoves](Q1Grover/BorrowedWidthMoves.lean)、[BorrowedWidth](Q1Grover/BorrowedWidth.lean) `Width.compress`、`four_width`、`five_width` | 极小表示不存在共享端点、可用空位或跨接；四层的借用线数和五层的中间层门数均可压至 $\lfloor n/3\rfloor$ 以内。 |
| [BorrowedSmall](Q1Grover/BorrowedSmall.lean) `Small.four_data`、[BorrowedThreshold](Q1Grover/BorrowedThreshold.lean) `four_small`、`separation_lower` | 至多四根数据线、任意有限数量的借用线均可在四层内消去；没有假定四层输入已是正规形。 |
| [BorrowedThreshold](Q1Grover/BorrowedThreshold.lean) `kStar_attained`、`kStar_pos`、`five_cost_kStar` | 在固定有限环境中，同作用四层实现实际触及的最少借用线数可达，五层消去至少省其三倍的门。 |
| [BorrowedAmbient](Q1Grover/BorrowedAmbient.lean) `Ambient.four_iff_of_action`、`Ambient.contract`、`Ambient.pack_cost`；[BorrowedDeadline](Q1Grover/BorrowedDeadline.lean) `Ambient.FourCost.eliminate_at_cap` | 删去闲置借用线或补线；比较不同借用宽度、同一门数上限的可行性，给出仅在数据线上的五层实现。 |
| [BorrowedExact](Q1Grover/BorrowedExact.lean) `exact_width`；[BorrowedCap](Q1Grover/BorrowedCap.lean) `cap_family`、`cap_universal`、`cap_jump` | 最坏宽度、固定门数的最小统一宽度、所有正级的深度跃迁。 |
| [BorrowedFiveCost](Q1Grover/BorrowedFiveCost.lean) `Q1Grover.BorrowedExample.FiveCost.serial_lower`、`five_cost_upper`、`five_cost_lower`；[BorrowedFiveParallel](Q1Grover/BorrowedFiveParallel.lean) `Copies.optimal_cost` | 初筛目标的纯数据 8 门最优性；任意正数 k 个副本四层需要 k 根借用线及至少 $12k$ 门。 |
| [BorrowedSharpCheck](Q1Grover/BorrowedSharpCheck.lean)、[BorrowedSharp](Q1Grover/BorrowedSharp.lean)、[BorrowedPenalty](Q1Grover/BorrowedPenalty.lean) `Sharp.penalty` | 第 7 类的纯数据 9 门、借用四层 12 门与最小宽度和深度。 |

`Q1Grover.BorrowedExample` 下的 [separation](Q1Grover/BorrowedExample.lean) 同时核验两份门表、无辅助位下界及行掩码与位运算的对应。[BorrowedBridge](Q1Grover/BorrowedBridge.lean) 中 `as_relation` 和 `as_list` 贯通两种层定义；`no_four_rel`、`four_on_six` 和 `no_three` 分别排除数据四层、给出六线四层、排除任意位置任意借用宽度下的三层。允许补空层。更多借用线闲置即可。[threshold_witness](Q1Grover/BorrowedThreshold.lean) 在同一六线环境中给出五数据线的严格分离。[直和证明](borrowed-direct-sum.md)另给这份实例的任意多个副本的核验范围。

**衔接与边界。** Lean 的 `kStar` 在给定环境中取最小值。`Ambient.four_iff_of_action` 对指定的数据线编号和数据作用 F 证明，换一组 b 根借用线后，`Four F b` 恰好等价于 `kStar ≤ b`：闲置线可删除，用得更少的实现可重标到现有借用线再补空闲线。标准编号的情形见 `Ambient.contract`。`eliminate_at_cap` 直接以可行性和同一预算下的宽度下界为前提。将逐实现不等式写成两个最小门数的差、线性时间分析以及从无相位置换推到带参考系的等式属于书面推理。Lean 未认证 Python 程序、完整五线枚举、外部论文结论或硬件性能。见[实验记录](../result/2026-12-18-borrowed-depth/README.md)与[总审计](../result/2026-12-18-borrowed-audit/README.md)。
