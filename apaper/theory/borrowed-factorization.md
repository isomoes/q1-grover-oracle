# 至多四层的 CNOT 直和分解

给定一张实现直和的门表，允许它在中途任意跨块连线。**至多三层时，逐层删掉所有跨块门即可。四层时，先分配独立恒等线，再把跨块的两步返回改成块内直连，仍能保持四层，且不增加门数。** 这给出了联合预算的充要条件，也约束了每一张门数最优表。

这里讨论固定标签的可逆二元线性电路。[五线块的直和](borrowed-direct-sum.md)给出特定族的下界；本页允许各块作用不同。构造实例和有限遍历见[程序记录](../result/2026-12-18-borrowed-direct-sum/README.md)。

## 1. 模型和分块

门 $i\to j$ 把 $x_j$ 改为 $x_j\oplus x_i$。全连接，每层是有向匹配，每根线至多参加一门。可补空层。按时间写门表 $L,U,V,R$，作用为 $H=RVUL$，每层都是自己的逆。门数按出现次数计。输入任意，输出逐标签指定，无免费置换。除第 7 节的外部环境外，线集均有限。

对一组线 $D$，记 $M_D$ 为层 $M$ 中两端都在 $D$ 的门。称 $H$ 沿 $D$ 分裂，若 $D$ 和补集的输出各只依赖本侧输入（`Split`）。等价地，两侧坐标子空间均被保持，逆表 $R,V,U,L$ 也分裂。下文用 $e_i$ 表示单点脉冲。只支撑在一侧的输入用于证明线性恒等式，不限制实际初值。

若对所有 $x$ 有 $H(x)_a=x_a$，且 $H(e_a)=e_a$，称 $a$ 为**独立恒等线**（`Fixed`）。两条件分别检查行和列；仅作控制的线即使原值不变，也可能影响别处。无此类线的作用称为 `Core`。将矩阵每个非对角 1 的行列标签相连，可逆性保证单点分量都是独立恒等线。其余连通分量给出最细的核心划分；也可将若干分量合成一个核心。

先从 $U,V$ 同时删去所有同向共同门，称所得表已约简。共同门的端点在这两层都不参加别的门，故成对抵消。以下直至计费均用约简后的层名。参见 [Reduced 与 trim](Q1Grover/BorrowedTrace.lean)、[Fixed 与 Path](Q1Grover/DirectSum/Return.lean)、[Split](Q1Grover/DirectSum/Assignment.lean)。

## 2. 半程返回与三层删门

设 $H$ 沿 $D$ 分裂。在前半程，若

$$
i\xrightarrow{L}a\xrightarrow{U}j,\qquad i,j\in D,\quad a\notin D,
$$

称为一次返回。反向半程把 $(L,U,V,R)$ 换成 $(R,V,U,L)$，门的箭头不变。

**路径引理。** 有 $i\ne j$，且 $R$ 必有从外部到 $j$ 的门。进一步，至少有下列一种情形：

1. $U$ 还有从 $i$ 发往外部的门；
2. $V$ 有 $i\to a$，$R$ 有 $a\to j$，且对支撑在 $D$ 的 $x$，有 $(ULx)_i=x_i$。

因此两种情形都保持上述源值。证明见下，对应 [Path.distinct、Path.routes](Q1Grover/DirectSum/Return.lean)。

**证明。** 输入 $e_a$ 时，前两层后支撑为 $\{a,j\}$。在 $V$ 消掉 $j$ 只能重复 $a\to j$，约简已排除。于是 $R$ 必有 $b\to j$，其中 $b$ 在 $V$ 后为 1，且 $b$ 必在外部，否则作为控制会在内部留下 1。

若 $i=j$，输入 $e_i$ 经前两层只剩 $e_a$。要清除外部的 $a$，必须有 $V:a\to k$ 和 $R:k\to a$，且 $k$ 在内部，否则外部仍有 1。约简保证 $k\ne j$。回到输入 $e_a$，$V$ 将 $k$ 置为 1，$R$ 保留它，矛盾。

现在 $i\ne j$。输入 $e_i$ 时，$UL$ 后 $a,j$ 都为 1，除 $i,a,j$ 外只有 $U$ 从 $i$ 发出的门才能产生新支撑。

- 若 $b\ne a$，对输入 $e_a$，$V$ 必从 $a$ 或 $j$ 向 $b$ 复制。对输入 $e_i$，同一门也翻转 $b$，而 $b$ 作为 $R$ 的外部控制最终须为 0。因此 $UL$ 后 $b$ 已为 1，迫使 $U:i\to b$。
- 若 $b=a$，对任意内部输入 $x$，$UL$ 后 $a$ 的值是 $x_i$，$R$ 不改它，故 $V$ 必有 $c\to a$ 且 $(ULx)_c=x_i$。若 $c=i$ 即得情形 2。否则用 $e_i$ 可知 $c=j$ 或 $U:i\to c$。两者都不能有 $c\in D$：对 $e_c$，$L$ 后 $c$ 仍为 1，前一种情况下 $a$ 为 0，后一种情况下 $i$ 为 0，故 $U$ 后 $c$ 仍为 1，与 $x_i=0$ 矛盾。因此 $c$ 在外部，得情形 1。证毕。

**三层删门定理。** 对任意直和划分，至多三层的实现逐层删除所有跨块门后作用不变，保留原层位及全部块内门。各块可以含恒等线。

**证明。** 右补空层使 $R$ 为空。路径引理排除前半程返回，反向半程没有第一步。对内部输入，$L$ 后内部值与 $L_D$ 相同；$U$ 的外部控制若能向内部送入非零值，必形成返回。因此中点内部值等于 $U_D L_D x$。从内部输出倒推，反向同理，故原内部作用为 $V_D U_D L_D$。分裂保证任意外部初值下结论相同。限制到 $D$ 与消去共同门可交换，故原表中块内共同门也可原位保留。逐块并行即得结论。见 [Short.lean](Q1Grover/DirectSum/Short.lean) 的 `short_delete`（单侧逐点相等）、`short_component`、`short_plain`（嵌入的有限块）。

## 3. 四层先分配恒等线

将所有独立恒等线单列为公共池。对每个原核心 $C$，只在某一半程有两端都在 $C$、中继为池中 $a$ 的返回时，把 $a$ 分给 $C$。记所得集合为 $A_C$，扩充块为 $D_C=C\cup A_C$。两半程始终查原核心。

**分配互斥且一次完成。** 以前半程为例。输入 $e_a$ 的最终支撑恰为 $\{a\}$，倒推 $R$，由第 2 节知 $R:a\to j$。令 $z=Lx$，则各 $z$ 坐标可独立取值。为归还 $a$，$V$ 须向 $a$ 加上 $z_i$，因为 $U,R$ 均以 $a$ 作控制，原值为 $z_a\oplus z_i$。$U$ 后每个坐标是自身或自身与另一坐标的和，故只有未作靶的 $i$ 能供给 $z_i$，即 $V:i\to a$。反向同理。于是已分配线四层都与本核心接触，匹配性排除重复归属。

扩充后跨边界的返回不可能以已分配线为端点，否则其伙伴必在原核心内。因而两端仍在原核心，中继若独立恒等，早已被分配，矛盾。扩充块仍与其补集分裂，因为移入的每个坐标只传递自身。见 [Assigned.touches、exclusive、closed、sides](Q1Grover/DirectSum/Assignment.lean)、[Split.grow](Q1Grover/DirectSum/Block.lean) 和[恒等中继的形状](borrowed-normal-form.md)。

## 4. 直连、强制换层与冲突

固定一个扩充块 $D$。把前、反半程跨其边界的返回各记作直连 $i\to j$，分别组成 $P,Q$。第 3 节保证每个这样的中继都不是独立恒等线。

**源、靶约束。** 前半程返回的源 $i$ 在 $U_D$ 不能作靶。否则若 $U:k\to i$，按路径引理，所有内部输入均满足 $(Lx)_k=0$，但输入 $e_k$ 即可反驳。同理另一返回也不能以 $i$ 为靶：若 $L:d\to b,U:b\to i$，取 $e_d$ 即得 $(Lx)_b=1$。每个源和靶又分别由匹配唯一确定路径，故 $P$ 是匹配，$Q$ 同理。$P$ 的靶必在 $R$ 作靶，不能成为 $Q$ 的源；反向亦然。两组间可同源或同靶，无源靶相接，因而各直连可交换。

**放置规则。** $P$ 默认放 $U_D$，因为 $j$ 原与外部相接，限制后空闲。唯一障碍是 $U_D:i\to k$。此时若保留块内门、只用中间两层，直连必须移至 $V_D$。以下证明那里一定放得下。

1. $U$ 已从 $i$ 发向内部，路径引理迫使 $V:i\to a,R:a\to j$。故 $i$ 在 $V_D$ 空闲。对任意输入，$i$ 在前两层保持，$a$ 所收两次 $i$ 抵消，输出行已归还。
2. 若 $j$ 在 $V$ 不作控制，输入 $e_a$ 的支撑 $\{a,j\}$ 经过 $V$ 不变，$R$ 后仅剩 $a$，于是列也归还，与中继非独立恒等矛盾。故有 $V:j\to z$。对 $e_a$，$V$ 后恰有 $a,j,z$ 非零，$R$ 已占用 $a,j$，不能再清除 $z$，所以 $z$ 在外部。故 $j$ 在 $V_D$ 也空闲。
3. $Q$ 不会以 $j$ 为靶，因为 $V$ 已以它为源。若 $Q$ 也从 $i$ 出发，必有 $R:i\to b,V:b\to d$，其中外部 $b\ne a$。输入 $e_i$ 时，$UL$ 后支撑限于 $i,a,j,k$，故 $b$ 为 0；$V$ 保持 $b$ 和 $i$，$R$ 却将 $b$ 置 1，违反分裂。结合源靶约束，移层门与整个 $Q$ 无公共端点。

反向交换两半程即得 $Q$ 的规则。上述证明对应 [Side.move](Q1Grover/DirectSum/Move.lean) 和 [Side.fit、free、apart](Q1Grover/DirectSum/Project.lean)。判忙只查保留的块内门。

**反例。** 用 `ij` 表示 $i\to j$，依次执行 `02 13 / 21 04 / 02 13 / 21 03`。输出为

$$
(x_0,\ x_1\oplus x_0,\ x_2,\ x_3\oplus x_2,\ x_4\oplus x_0).
$$

两核心为 $\{0,1,4\}$ 与 $\{2,3\}$。单纯删跨门只剩 `04`。前向 `02,21` 需补 `01`，因 `04` 占用 0 而换至 $V$；反向 `21,13` 补 `23`，留在 $V$。见[正反控制第 6、7 行](../result/2026-12-18-borrowed-direct-sum/attempt-01/primary/controls.jsonl)。这里的强制性仅针对上述保留和插入规则。

## 5. 中点重组与门数

对内部输入 $x$ 令 $y=Hx$。投影到 $D$ 后，前两层只可能通过返回额外送入 $x_i$，且 $L_D,U_D$ 不改变相应源，故中点等于 $P U_D L_D x$。从内部输出 $y$ 反推同一中点，得到 $Q V_D R_D y$。逐层取逆可知内部作用按时间为

$$
L_D,\quad U_D,\quad P,\quad Q,\quad V_D,\quad R_D .
$$

将各组分为留层和换层两部分，按第 4 节合并为

$$
L_D,\quad U_D\cup P_{\rm 留}\cup Q_{\rm 换},\quad
V_D\cup Q_{\rm 留}\cup P_{\rm 换},\quad R_D .
$$

只需交换直连之间的次序。各并集是匹配，分裂将内部等式推广到任意输入。各扩充块并行，未分配线闲置，故完整作用及标签不变。见 [Side.half、project](Q1Grover/DirectSum/Project.lean) 和 [Side.schedule、realizes、price](Q1Grover/DirectSum/Schedule.lean)。

设原表 $g$ 门，预删 $p$ 次门操作；余下先数触及未分配线的 $u$ 次，再数不同扩充块之间的 $c$ 次。新增直连 $r$ 次，输出 $h$ 门。每次直连占用两次跨门：外层按源所属块计，内层按靶所属块计。两端决定同一块，中继非恒等，故两门均在 $c$ 内。每个出现位置至多付一次，因为层号确定半程，匹配确定另一步。于是

$$
2r\le c,\qquad g-h=p+u+c-r\ge p+u+\lceil c/2\rceil .
$$

这是对上述同时分块算法的逐表计数。Lean 的 [Side.bound](Q1Grover/DirectSum/Charge.lean) 与 [restrict_block](Q1Grover/DirectSum/Block.lean) 用局部形式：若块内原门数为 $I_D$，按外层源、内层靶归入该块的门数为 $T_D$（含内部门），则局部门数 $m_D$ 满足 $2m_D\le T_D+I_D$。对两块求和，令 $G=g-p$，得到 [distribute](Q1Grover/DirectSum/Distribution.lean) 与 [joint_cost](Q1Grover/DirectSum/Budget.lean) 的界

$$
2(m_1+m_2)+\underbrace{G-I_1-I_2}_{\mathrm{waste}}\le 2G .
$$

这里 `waste` 连触及未分配线的门也计入。该界已足以排除最优表中的任何浪费；它没有单独为 $u$ 写出全额节省。

## 6. 联合预算与全部最优表

按 [FourCost 与 Four 的定义](Q1Grover/BorrowedAmbient.lean)，记 $B_F(b,g)$ 为用 $b$ 根任意初值、逐点归还的额外线，至多四层、至多 $g$ 门实现 $F$ 的可行性；允许闲置。记 $W_F(b)$ 为不限门数的可行性。若目标本有 $t$ 根独立恒等线，去掉它们所得作用为 $F^\circ$，则

$$
B_F(b,g)\iff B_{F^\circ}(b+t,g).
$$

线性保证抽出的列只作用于自身，行保证原值归还。把标签同时对应到两侧门表即可互换，运行时不做置换。见 [Pool.lean](Q1Grover/DirectSum/Pool.lean) 的 `identity_pool`、`focus_core`、`remove_identities`。因此要先汇集独立恒等线，不能把原有归属强加给它们。

**直和预算定理。** 对有限个核心 $F_t$，

$$
B_{\bigoplus_t F_t}(b,g)
\iff
\exists (x_t,m_t)_t:\quad
\sum_t x_t\le b,\quad \sum_t m_t\le g,\quad
\forall t,\ B_{F_t}(x_t,m_t).
$$

必要性由互斥分配、局部重组和计费得到；充分性取互不相交的池子集，局部表补空层并行，多余线闲置。去掉门数约束即得宽度判据；$b=0$ 时各块都只能用本块线。Lean 的 [budget_iff、width_iff、zero_iff](Q1Grover/DirectSum/Budget.lean) 允许两个不同线型；核心直和仍为核心，故可递推。[batch_iff](Q1Grover/DirectSum/Batch.lean) 直接表述了共用线型、作用可异的 `Fin k` 族，含空族。

**两个精确推论。** 设 $F$ 为核心，下列单块规则都须对全部非负整数 $x,m$ 成立。见 [rectangle、staircase](Q1Grover/DirectSum/Batch.lean)。

- 矩形：若 $B_F(x,m)\iff x\ge w\land m\ge c$，则 $k$ 份可行当且仅当 $b\ge kw,\ g\ge kc$。逐块相加给出必要性，每块取角点给出充分性。
- 阶梯：若 $B_F(x,m)\iff m\ge c\land(x=0\Rightarrow m\ge c+s)$，则 $k$ 份可行当且仅当 $kc\le g$ 且 $k(c+s)\le g+bs$。至多 $\min(k,b)$ 块能各省 $s$ 门，给这么多块各一根恰可达到，最少门数为 $kc+(k-\min(k,b))s$。两式也覆盖 $k=0$。

**隔离的量词。** 固定 $b$ 及四层上限，取实现该直和的任一门数最少表。若有中间共同门，预删使门数严格下降；若有触及闲线或跨扩充块的门，第 5 节给出严格下降。故原表已经约简，按该表分配后每门都在某一扩充块内。每块对其实际所得宽度也门数最少，否则可单独替换。此论证对有限多核心同时成立。[optimal](Q1Grover/DirectSum/Budget.lean) 的直接陈述是**两个核心**、给定宽度、对所有可行门数上界均有最小性，结论为 `Reduced`、扩充块互斥和四层 `Covered`。多块及局部最小性是上述书面推论。不同最优表的分配可不同；结论不要求所有恒等线闲置，也不覆盖只最小化深度或只最小化宽度的表。

## 7. 局部宽度与任意环境中的硬度

对有限线型上的作用 $F$ 和自然数 $k$，[hard_iff](Q1Grover/DirectSum/Universal.lean) 给出

$$
\mathrm{Hard}(F,k)\iff
\mathrm{Core}(F)\ \land\ \bigl(\forall b,\ W_F(b)\iff k\le b\bigr).
$$

[Combine.Hard](Q1Grover/BorrowedCombineModel.lean) 要求保零、无独立恒等坐标、在 $k$ 根额外线上可实现，并要求以下环境下界。把块单射嵌入任意线集，假定所有输入的块输出均为 $F$ 作用于块输入，且仅在块内有支撑的输入仍仅在块内有支撑。则至少有 $k$ 根互异的块外独立恒等线，**每根在第一层都与块接触**。外部其余作用可以非平凡。

**证明。** 从 `Hard` 出发，对普通实现取外部为 $b$ 根归还线，环境下界给出 $b\ge k$；反向由上界补闲线。反过来，阈值在 $b=k$ 给出实现，故也保零。对任意上述嵌入，块输出假设给出一侧独立性；两个外部输入相同的状态之差仅支撑在块内，由线性和支撑保持得到另一侧独立性。约简不改第一层。按第 3 节分配，每根所得线在第一层与块相接，故即使外部无限，匹配和块有限性也保证分配集 $A$ 有限。第 4、5 节的局部重组只用本块与 $A$，拉回标签即得 $W_F(|A|)$，故 $|A|\ge k$，任选其中 $k$ 根即证。见 [split_of_action](Q1Grover/DirectSum/Block.lean) 及 [finite_pool、restrict_width、force](Q1Grover/DirectSum/Universal.lean)。无限环境这里只推宽度，不对无限门表计费。

## 8. 证据范围

以上链接定位 [DirectSum 源码](Q1Grover/DirectSum/) 中的模型声明。`Short.lean` 随主线联编；包括它在内的构建状态以[独立重建记录](../result/2026-12-18-borrowed-audit/README.md)所列入口和版本为准。声明定位本身不代表已通过重建。

[factor.py](../code/borrowed_depth/direct_sum/factor.py) 从完整作用自动求分量并同时改写；[check.py](../code/borrowed_depth/direct_sum/check.py) 另用基向量模拟、分量合并和门位置集合核对。Lean 中的分裂、核心等前提由数学论证连接到该算法；没有在 Lean 中验证 Python 源码、枚举驱动或输出文件。[有限复核](../result/2026-12-18-borrowed-direct-sum/program.md)检查实现对应性，不能推出任意宽度结论或给定输出的最优性。
