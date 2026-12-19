# 同一矩阵在四层内，借一根线最早何时能省门？

2026-12-19。固定线号、全连接、每层为有向匹配，可补空层。数据有 $n$ 位，另给任意初值的 $b$ 位，要求每个输入 $(x,y)$ 都变成 $(Fx,y)$。只计 CNOT。记 $B_F(b,g)$ 为至多四层、至多 $g$ 门可行；$W_F(b)$ 只限制四层。以下始终允许中间跨块、借用线互连。

**答案。** 要求较窄一侧已经有四层实现。额外宽度能严格降低某一矩阵的最少门数，当且仅当 $n\ge8$；在该规模能分开两边的最小预算是

$$
c(n)=\left\lceil\frac{n+20}{2}\right\rceil .
$$

每个规模都能用**零根对一根**取等。例如八线有一份矩阵从 15 门降至 14 门，九线有一份从 16 降至 15。两边的最小深度都为四。相较之下，[五线首次省层的例子](borrowed-normal-form.md#7-五线紧例)在不借线时根本不能达到四层。

## 1. 比较同一矩阵

对有四层解的 $F$，记 $k_*(F)$ 为最小借用宽度；对有预算内解的 $F$，记 $k_g(F)$ 为该预算内的最小宽度。总有 $k_*\le k_g$。定义

$$
\begin{aligned}
\operatorname{Gap}(F,g)&:\iff
   \exists a,b,\ W_F(a)\land B_F(b,g)\land\neg B_F(a,g),\\
\operatorname{Step}(F,k,g)&:\iff
   k>0\land W_F(k-1)\land B_F(k,g)\land\neg B_F(k-1,g).
\end{aligned}
$$

补闲线保持可行，故 `Gap` 等价于 $k_g>k_*$，也等价于存在 `Step`：取 $k=k_g$，有 $a<k\le b$。这允许多借任意根。由[联合门槛](borrowed-budgets.md#1-精确门槛)和较窄寄存器的匹配容量，

$$
1\le k\le w(n),\qquad n+h_k\le2g,\qquad
g<4\left\lfloor\frac{n+k-1}{2}\right\rfloor ,
\quad h_1=18,\ h_2=29,\ h_k=13k\ (k\ge3).
\tag{1}
$$

末式必须严格，因为 $W_F(k-1)$ 已给出一份表。$n\le4$ 时 $w(n)=0$；$n=5,6,7$ 只可能 $k=1$，下限依次为 12、12、13，严格上限为 8、12、12，无解。八线的 $k=2$ 要求 $19\le g<16$，所以八线只能 $k=1$，初筛留下 $g=13,14,15$。

若 $F$ 有 $t$ 个**行和列均固定**的坐标，[恒等线池等价](borrowed-factorization.md#6-联合预算与全部最优表)将其移到借用一侧，剩余作用在预算内的最小宽度恰为 $k+t$。任一更小宽度的解可补齐至 $k+t-1$ 再移回，矛盾。因此

$$
k+t\le w(n-t),\qquad n-t+h_{k+t}\le2g.
\tag{2}
$$

特别地，若 $2g<n+28$，则 $k=1,t=0$。这一步排除了把独立恒等数据线藏在较窄一侧的情形。只原值输出但还控制别的坐标的线不能移动。

## 2. 低门数迫使中继局限在七点内

反设 `Gap` 成立且 $2g<n+20$。由 (1)–(2)，$k=1$、无独立恒等数据线，且**另有一份纯数据四层解**。先取预算内的借一根线的解。按[四层正规形](borrowed-normal-form.md#3-四层正规形及其逆构造)提取并重展开，必须恰有一个中继，否则已有预算内纯数据解。把中继写成等效直连，按时间记

$$
L,\quad U,\quad E,\quad V,\quad R,\qquad
p_0=|L|+|U|+|V|+|R|,\qquad p_0+4\le g .
$$

这里用两次最小性。第一，在同作用、展开费用不增的正规形中，不能消掉中继。第二，固定中继、作用与普通总门数 $p_0$，令 $|U|+|V|$ 最小。第二次选择保证第一种最小性仍成立。

令 $S_X$ 为匹配 $X$ 的端点集。记

$$
T=S_U\cup S_V,\quad m=|S_U\cap S_V|,\quad
\ell=|S_L\cap T|,\quad r=|S_R\cap T|,\quad
s=|(S_L\cap S_R)\setminus T|.
$$

**局部条件。** 逐门交换控制和目标对应逆转置，保持两种最小性和配对。可先把中继化为 $E=x\to y$ 的正向类型。由[伙伴、分叉和交换引理](borrowed-low-width.md#3-两个同源门的局部改写)，去掉箭头后有

* $xp,qa\in U$，$qy,pb\in V$。$x,y,p,q$ 互异，$a,b$ 可相同。$L,V$ 不用 $x$，$U,R$ 不用 $y$。
* 在 $L$，$y,p$ 分别配给 $T\setminus\{y,p\}$ 的点；在 $R$，$x,q$ 分别配给 $T\setminus\{x,q\}$ 的点。另有 $b\in S_U\cup S_L$ 和 $a\in S_V\cup S_R$。右侧条件可用时间反转与控制、目标对调后的左侧局部推理。
* $U$ 中不接触 $x$ 的边必接触 $S_L$，也必接触 $S_V\cup S_R$。否则两端避开中继，可分别前移至 $L$，或越过中继及 $V$ 后移至 $R$，减少中间门数。$V$ 中不接触 $y$ 的边满足反向条件。特殊边 $xp,qy$ 单独处理。

完整条件及其推导见 [Frame](Q1Grover/Tradeoff/Tight/Frame.lean)、[minimize](Q1Grover/Tradeoff/Tight/Moves.lean)、[localFrame](Q1Grover/Tradeoff/Tight/Local.lean) 和 [extract](Q1Grover/Tradeoff/Tight/Extract.lean)。

**端点计数。** 中继两端都在 $T$。若有数据线不在四个普通匹配的并集中，它也是独立恒等坐标，矛盾。按 $U,V,L,R$ 的顺序加入端点，每次计入已出现的点，得到

$$
m+\ell+r+s=2p_0-n\le2g-8-n\le11.
\tag{3}
$$

其中 $s$ 排除 $T$，否则同一端点会重复收费。因 $p,q$ 及每个外层至少两条内部边，$m\ge2$，$\ell,r\ge4$。

**中间层还有两个不能使用的计数位置。** 设 $A=S_L\cap S_U$，$B=S_L\cap T$，$D=(S_U\cap S_V)\cup(B\setminus A)$。每条 $U$ 边接触 $A$：$xp$ 选 $p$，其余用禁止前移条件。故 $|U|\le |A|$。$y,b$ 是 $D$ 中两个不同的点，前者被 $L$ 使用，后者被 $U$ 或 $L$ 使用。每条 $V$ 边都接触 $D\setminus\{y,b\}$：$qy,pb$ 可分别选 $q,p$，其余边避开这两个被扣除的点，并因不能跨层左移而接触 $S_U\cup S_L$。由匹配性及 $|D|\le m+\ell-|A|$，再反向使用同一计数，

$$
|U|+|V|+2\le m+\min(\ell,r).
\tag{4}
$$

**封闭支撑。** 对调时间方向使 $\ell\ge r$。式 (3) 强制 $r=4$，$m+\ell+s\le7$。因此 $R$ 触及 $T$ 的边均在 $T$ 内。将 $T$ 经 $L$ 的所有伙伴加入，得集合 $C$。因 $L$ 至少用了四个内部端点，式 (4) 给出

$$
|C|\le |T|+\ell-4
=2(|U|+|V|)-m+\ell-4
\le m+\ell\le7 .
$$

$C$ 对 $U,V,L$ 封闭。若添了新点，则 $\ell\ge5$，由 (3) 知 $s=0$；这些 $T$ 外的 $L$ 端点均不被 $R$ 使用。因此四个普通层及中继都不越过 $C$ 的边界。每个普通层在 $C$ 内至少两门，合计至少八门。见 [Frame.small](Q1Grover/Tradeoff/Support/Small.lean)。

## 3. 纯数据替换与首次下界

整个作用关于 $C$ 和其补集分块。取之前保留的**另一份**纯数据四层实现，它的中间门可以任意跨块。因两侧均无独立恒等坐标，[四层直和分解](borrowed-factorization.md#6-联合预算与全部最优表)从中给出只用 $C$ 的四层实现。这里需要直和投影；直接删除另一张表的跨块门可能改变作用。该局部实现至多用 $4\lfloor |C|/2\rfloor\le12$ 门。

保留原正规形在补集上的普通门，用上述至多十二门替换 $C$ 内至少八个普通门和四个中继门，得到纯数据四层表，门数至多 $p_0-8+12\le g$，矛盾。故对每个目标，

$$
\operatorname{Gap}(F,g)\Longrightarrow n\ge8,\qquad 2g\ge n+20 .
$$

这排除了八线 13 门，不依赖候选发生器的覆盖率。证明见 [Threshold](Q1Grover/Tradeoff/Threshold.lean) 的 `gap_iff`、`necessary`、`stable`，[Active](Q1Grover/Tradeoff/Active.lean) 的 `Step.focus_bound`，[replace_small](Q1Grover/Tradeoff/Replace.lean) 和 [Gap.lower](Q1Grover/Tradeoff/Lower.lean)。

## 4. 达到门槛

行掩码的第 $i$ 位对应输入 $i$，线号从 0 开始。取

$$
F_8=(81,27,141,55,80,47,64,128),\quad
F_9=(81,27,141,55,80,47,64,128,384).
$$

八线的两张表如下。每个二元组为 $(控制,目标)$，各行按时间先后。$z$ 是一根借用线。

| 层 | 纯数据 | 另借一根 |
|---|---|---|
| 1 | `(0,1) (2,5) (4,3) (6,7)` | `(1,5) (3,2) (0,z)` |
| 2 | `(3,1) (4,5) (6,0) (7,2)` | `(0,2) (4,3) (z,1)` |
| 3 | `(1,5) (3,2) (4,0) (6,7)` | `(2,5) (3,1) (6,4) (0,z)` |
| 4 | `(0,2) (5,3) (6,4)` | `(4,0) (5,3) (7,2) (z,1)` |

九线的纯数据表只在末层加 $(7,8)$；借线表令 $z=9$，首层加 $(7,8)$。逐行异或给出相同数据作用及借用位恒等。两种宽度合计分别为 15 / 14 门、16 / 15 门。

**有限下界仅需检查纯数据侧。** 同时追踪原矩阵与逆转置，在第二与第三层间令逐行标签相等。任一真实首尾匹配均通过逐端口的相容条件；内层每个非空端口强制更新伙伴的另一标签，若两侧均不能空闲则该层该位置必须付一个端点。对每个保留首尾对，将两外层端点数与各行内层所需端点数下界相加。最小值分别为 30、32。因为每门只有两个端点，纯数据下界就是 15、16 门。枚举允许保留假阳性，须证明真实解无遗漏。

* [Whole](Q1Grover/Tradeoff/Whole.lean)、[Middle](Q1Grover/Tradeoff/Middle.lean) 给出相容性和费用的必要条件。[Prefix.complete、cost_bound](Q1Grover/Tradeoff/Prefix.lean) 在选择门时同时预留两端，再补全匹配；[Intervals.join、finish](Q1Grover/Tradeoff/Intervals.lean) 连接连续批次，检查最终长度。批次边界由程序选择，覆盖性、表和下界都由内核核验。
* [Boundary8](Q1Grover/Tradeoff/Boundary8.lean)、[Boundary9](Q1Grover/Tradeoff/Boundary9.lean) 各自的 `optimal` 排除更便宜的纯数据表。借任意根仍不能比右表更便宜，否则违反第 3 节的 `Gap.lower`。若三层可行，删去触及借线的门即得纯数据至多 $3\lfloor n/2\rfloor=12$ 门，亦矛盾。见 [of_optima](Q1Grover/Tradeoff/Curve.lean) 与 [Boundary8.curve、Boundary9.curve](Q1Grover/Tradeoff/First.lean)。
* 八线的另一个目标 `(60,43,5,206,61,32,100,230)` 在相同期限下为 16 / 15 门；该例用 [Register8](Q1Grover/Tradeoff/Register8.lean) 和 [Register9](Q1Grover/Tradeoff/Register9.lean) **分别**检查两宽下界，再用联合门槛排除更多借线的改进。见 [Witness.curve](Q1Grover/Tradeoff/Witness.lean)。结合 (1) 和第 3 节，[eight_iff](Q1Grover/Tradeoff/First.lean) 给出八线**恰好**在预算 14 或 15 可出现分离；可使用不同目标。

## 5. 所有规模及副本

从 $F_8$ 或 $F_9$ 起，每次直和一个两线单 CNOT。这个块没有独立恒等坐标，借任意根也不能少于一门。由直和预算定理，两边的最小门数都增加一，恰合 $c(n+2)=c(n)+1$。三层若可行，逐层删跨块门会给出原块的三层解，矛盾。此处追加两根**参与计算**的数据线，单纯补闲线会改变借用池。

记所得核心为 $F_n$。对任意 $k>0$ 份，最小深度仍为四，四层最少门数为

$$
g_b(4,F_n^{\oplus k})=k(c(n)+1)-\min(k,b).
$$

由[阶梯公式](borrowed-factorization.md#6-联合预算与全部最优表)，一根线至多分配给一个副本，对 $\min(k,b)$ 个副本各给一根取等。门数公式也覆盖 $k=0$，空目标深度为零。分片 18 另有 $16k-\min(k,b)$。见 [Curve.copies_cost、copies_depth、adjoin](Q1Grover/Tradeoff/Curve.lean)。

**量词。** [First.lean](Q1Grover/Tradeoff/First.lean) 中 `first` 给出

$$
(\exists F,\exists g\le G,\ \operatorname{Gap}(F,g))
\iff n\ge8\ \land\ n+20\le2G .
$$

`first_borrow` 把两宽固定为 $0,b$，右侧再加 $b\ge1$。`Gap.near` 在 $2g<n+28$ 时强制 `Step F 1 g` 且 `Core F`。`family`、`sharp` 给取等族。这里 $G$ 是**挑选分离预算的上限**；例如八线 $G=16$ 时可选 14，但 16 本身不再分离。$k$ 份在 $kn$ 线上也不要求仍是该规模的第一例。

[投影行下界](borrowed-projection.md)进一步给出同一族在所有更长期限下的精确门数。它与这里的首次预算下界各有独立的证明。另见[探索、超时、全宽计数与分批核验记录](../result/2026-12-18-borrowed-tradeoff/README.md)和[受限重建](../result/2026-12-18-borrowed-audit/README.md)。测前容量分析保存在[初筛源码包](../result/2026-12-18-borrowed-tradeoff/attempt-01/source.tar.gz)。
