# 四层全连接 CNOT：一根、两根中继的门数下界

固定 $n$ 根数据线的输入输出位置。每层是有向匹配，可为空；每门 $u\to v$ 将 $v$ 改为 $v+u$，加法在 $\mathbb F_2$ 上。记 $\mathcal C(F,b,g)$ 表示在这 $n$ 根线和 $b$ 根借用线上，有至多四层、总计至多 $g$ 门的电路，对**所有**输入 $(d,h)$ 实现 $(F(d),h)$。允许闲置借用线。

**下界。** 对任意自然数 $n,g$ 和任意 $n$ 位作用 $F$，

$$
\begin{aligned}
\mathcal C(F,1,g)\ \land\ \neg\mathcal C(F,0,g)&\implies n+18\le 2g,\\
\mathcal C(F,2,g)\ \land\ \neg\mathcal C(F,1,g)&\implies n+29\le 2g.
\end{aligned}
$$

两项前提用的是**同一个门数上限**。无需假设 $g$ 已经最小，也无需排除用更多门、较少借用线的四层实现。以下只证明下界；取等门表及其适用的全部 n 见[联合预算定理](borrowed-budgets.md#3-每一级都能取等)。

## 1. 计费与最小性

全篇从左到右按时间列门，花括号内并行。用[四层正规形](borrowed-normal-form.md#3-四层正规形及其逆构造)把一份实现化成数据作用

$$
L,\ U,\ A,\ B,\ V,\ R .
$$

$L,U,V,R$ 是四层中的普通数据门，$A,B$ 是两组中继的等效直连门。每条直连门与 $U,V$ 和其他直连门都交换。记

$$
d=|L|+|U|+|V|+|R|,\qquad k=|A|+|B|,\qquad
c=d+k,\qquad G=d+4k=c+3k .
$$

正规形可用 $k$ 根借用线展开为四层 $G$ 门。提取再展开不增加原门数，且 $k\le b$。在上述任一前提下必有 $k=b$：否则重标借用线并补闲线就会给出 $\mathcal C(F,b-1,g)$。同理，任何同作用的合法正规形，只要 $G'\le G$，就必有 $k'\ge k$。这里允许重选全部匹配，包括首尾层。

区分以下条件（均比较同作用的合法表示）：

| Lean 条件 | 在什么范围内要求中继数最少 |
|---|---|
| `Two.Optimal` | 展开门数 $G'\le G$ |
| `GateBound.Tight` | 普通数据门加直连门的总数 $c'=c$ |
| `Width.Minimal` | 再固定 $L,R$，中间作用和中间的普通门加直连门总数不变 |

第一项推出第二项，因为固定 $c$ 少一条中继就省三门；第二项推出第三项。反向推理缺少依据：删一条中继时，第一项允许 $c$ **增加至多三**。后文的补门正要用这份余量。单中继的 Lean 证明把第一项所需的排除条件单列为 `One.Block`：不存在同作用、至多 $d+4$ 门的纯数据四层实现。另见[无门数限制的宽度问题](borrowed-width.md)，其中 `Width.Best` 在所有同作用正规形中比较中继数。

## 2. 必忙位置与重叠恒等式

先用[共享端点、空位与跨接的消去](borrowed-normal-form.md#5-保持四层时能压到多窄)。这些移动保持 $c$：即使两直连门相同，也可各放入一个中间层。于是中继端点两两不同。每条中继按**忙的层**命名端点：$x_i$ 在 $U$ 忙、在 $L,V$ 空闲；$y_i$ 在 $V$ 忙、在 $U,R$ 空闲。若相应中间层不忙，直连门就能并入该层。记伙伴为 $p_i,q_i$：

| 类型 | $U_i$ | $E_i$（直连） | $V_i$ |
|---|---|---|---|
| A | $x_i\to p_i$ | $x_i\to y_i$ | $q_i\to y_i$ |
| B | $p_i\to x_i$ | $y_i\to x_i$ | $y_i\to q_i$ |

例如用借用线 $h$ 展开 A，四层依次加入 $x_i\to h,h\to y_i,x_i\to h,h\to y_i$；B 逐门反向。令 $X,Y,P,Q$ 依次为 $x_i,y_i,p_i,q_i$ 的集合。$P,Q$ 各有 $k$ 个元素，均与 $X\cup Y$ 不交：同层伙伴互异，若 $U$ 配对两个 $X$ 端点，只能是 A、B 之间的跨接，可把这门移入 $V$，把两条直连门放入 $U$；$V$ 对称。暂不假定 $P,Q$ 互斥或相等。

两种对称操作都保持计费和最小性：

- 反转时间得到逆作用，交换 $L,R$ 和 $U,V$，同时交换 $x_i,y_i$ 及 $p_i,q_i$，A、B 互换。
- 保持时间顺序、逐门反向也交换 A、B，端点名字不变。其作用是原矩阵的逆转置（每个 CNOT 都是对合），故等式两边可同时这样变换。两种操作合用即转置。

若 $y_i$ 在 $L$ 空闲，直接把 $E_i$ 并入 $L$。若 $p_i$ 在 $L$ 或 $V$ 空闲，把 $U_i$ 移入该层，再把 $E_i$ 并入 $U$。所移的 $U_i$ 与越过的直连门交换，且 $x_i$ 在目的层空闲。三种移动都保持 $c$ 并少一条中继，故不可能。反转时间得到另一侧的限制。

以 $S_M$ 表示普通层 $M$ 的忙线集合，令 $T=S_U\cup S_V$。上述结论合为

$$
P\cup Q\subseteq S_U\cap S_V,\qquad
D_L:=Y\cup P\subseteq S_L\cap S_V,\qquad
D_R:=X\cup Q\subseteq S_R\cap S_U .
$$

四个普通层覆盖全部数据线。否则未覆盖的线也不属于 $X\cup Y$，可把一条中继的四门原样放到这根闲置数据线上，逐点归还，展开门数不变而少用一根借用线，违反前提。该线仍计入 n，数据的输入输出位置不变。

定义

$$
m=|S_U\cap S_V|,\quad \ell=|S_L\cap T|,\quad r=|S_R\cap T|,\quad
s=|(S_L\cap S_R)\setminus T| .
$$

先合并中间两层，再加入首层、末层。每条线首次出现以后，每再出现一次计一次重叠。因 $|S_M|=2|M|$，

$$
2d=n+\underbrace{m+\ell+r+s}_{\Omega},\qquad
2g\ge 2G=n+8k+\Omega . \tag{1}
$$

这里末层贡献为 $r+s$，两部分不交。即使一根线在四层都忙，它也只贡献 $m,\ell,r$ 各一次。目标分别是 $\Omega\ge10,13$。

## 3. 两个同源门的局部改写

取一条 A，省略下标，摘出 $U_i=x\to p$ 和 $E_i=x\to y$。余下的 $U$ 不碰 $x,y,p$，$L,V$ 均不碰 $x$。两个同源门交换，因此可任选 $(u,v)=(y,p)$ 或 $(p,y)$，把摘出的两门按 $x\to u,x\to v$ 处理。这里只交换两门的书写次序，不交换别层的线号。下列替换中未列的门留在原层。

**同一条中继不能有 $p=q$。** 否则

$$
(x\to p),\ (x\to y),\ (p\to y)
\ \equiv\ (p\to y),\ (x\to p).
$$

两边都给出 $p'=p+x,\ y'=y+p$。右边分放 $U,V$；摘门后 $U$ 空出 $p$ 且原本不用 $y$，$V$ 空出 $p$ 且原本不用 $x$。

**$L$ 不能配对 $y,p$。** 取方向为 $u\to v$，则

$$
(u\to v),\ (x\to u),\ (x\to v)
\ \equiv\ (x\to u),\ (u\to v).
$$

右边分放 $L,U$，两边均有 $u'=u+x,\ v'=v+u+x$。摘门后两层都有所需空位。

**$D_L$ 中每根线的 $L$ 伙伴都在 $T$。** 设 $u$ 的伙伴 $z\notin T$。于是 $z$ 不在任何中继端点上，且与 $x,u,v$ 互异。删去这条 $L$ 门和摘出的两门，按下表补入：

| 原 $L$ 门 | $L$ | $U$ | $V$ |
|---|---|---|---|
| $z\to u$ | $x\to u$ | $\{z\to u,x\to v\}$ | 空 |
| $u\to z$ | $x\to u$ | $\{u\to z,x\to v\}$ | $x\to z$ |

第一行是同靶交换。第二行提前更新 $u$ 会使 $z$ 多收到 $x$，故在 $V$ 补一次。此时 $x,z$ 在原 $V$ 都空闲；原 $U$ 的余门不碰 $x,u,v,z$，所以既可把原 $L$ 门移过这些余门，也能放下表中并行的两门。原局部展开费为 $1+1+4=6$，替换至多四门。所有新门都避开其余中继端点，因而可越过其余直连门，也不破坏展开限制。B 型逐门反向，右侧反转时间。特别地，$D_R$ 中每根线的 $R$ 伙伴也在 $T$。

### 一根中继

$p\ne q$ 给出 $m\ge2$。$L$ 中 $y,p$ 都忙又不能互配，其两个伙伴互异，都在 $T$ 且在 $\{y,p\}$ 外，故 $\ell\ge4$。右侧同理 $r\ge4$。由 (1)，$2g\ge n+8+2+4+4=n+18$。

## 4. 两根中继：外接怎样计数

以下 $k=2$。$D_L,D_R$ 各有四根线。把 $D_L$ 中各线的 $L$ 伙伴组成集合，再去掉 $D_L$，所得记为 $Z_L$，称为左侧外接点。右侧同样定义 $Z_R$。由第 3 节，

$$
\ell\ge4+|Z_L|,\qquad r\ge4+|Z_R|.
$$

若 $L$ 在 $D_L$ 内有 $j$ 门，其余 $4-2j$ 根线各接一个不同的外点，故 $|Z_L|=4-2j$。右侧亦然。特别地，一侧只要外接就至少多两次重叠。注意，$\ell$ 的额外位置也可能来自一条两端都在 $D_L$ 外的门，此时不能用外接点的偶性断言 $\ell$ 为偶数。

## 5. 异伙伴集合：$P\ne Q$

取 $q=q_i\in Q\setminus P$。因 $q$ 在 $U$ 忙，设其门为 $F_0$，连接 $q,a$，方向任意。两端都在 $X\cup Y\cup P$ 外：$Y$ 在 $U$ 空闲，$X$ 与 $P$ 已在 $U$ 一一配完。逐门反向后可设第 $i$ 条为 A，记 $H=q\to y,\ E=x\to y$。以下三种空位都会让我们把 $H$ 提到 $U$，把 $E$ 当普通门放入 $V$，从而删去这条中继。

### 三种不可能的空位

表中先删原 $U$ 的 $F_0$、原 $V$ 的 $H$ 和中继 $E$；第三行还删原 $L$ 的 $G_0$。空格表示不补门。$J,K,Z$ 各为零或一门。

| 假设 | $L$ | $U$ | $V$ | $R$ |
|---|---|---|---|---|
| ① $q,a$ 在 $L$ 都空闲 | $F_0$ | $H$ | $E$ | |
| ② $a$ 在 $V,R$ 都空闲 | | $H$ | $\{F_0,E\}$ | $Z$ |
| ③ $L$ 用 $G_0$ 将 $q,a$ 之一连到 $b$，另一端在 $L$ 空闲，且 $b$ 在 $U,V,R$ 都空闲 | $F_0$ | $\{J,H\}$ | $\{K,E\}$ | $Z$ |

① 保持 $F_0,H$ 的先后。② 用

$$
F_0,\ H\ \equiv\ H,\ F_0,\ Z,
\qquad Z=\begin{cases}a\to y& F_0=a\to q,\\
\varnothing& F_0=q\to a.\end{cases}
$$

前一种补回 $y$ 少收到的 $a$，后一种同源交换。$a$ 在 $V,R$ 的空位和 $y$ 在 $R$ 的空位保证可放。

③ 先做 $G_0,F_0\equiv F_0,J,K$。下表给出全部方向，横栏为 $G_0$，每格按时间列 $(J,K)$，横杠为空门：

| $F_0$ | $q\to b$ | $b\to q$ | $a\to b$ | $b\to a$ |
|---|---|---|---|---|
| $q\to a$ | $(-,q\to b)$ | $(b\to a,b\to q)$ | $(a\to b,q\to b)$ | $(b\to a,-)$ |
| $a\to q$ | $(a\to b,q\to b)$ | $(-,b\to q)$ | $(a\to b,-)$ | $(b\to a,b\to q)$ |

同源或同靶时只需交换。另四格是链式依赖：对互异的 $u,v,w$，交换 $u\to v$ 与 $v\to w$ 的先后会使 $w$ 相差 $u$，补 $u\to w$ 即可，补门与原两门均交换。再用②的规则把 $K$ 移过 $H$：仅 $K=b\to q$ 时补 $Z=b\to y$。总计

$$
G_0,\ F_0,\ H\ \equiv\ F_0,\ J,\ H,\ K,\ Z .
$$

核对嵌回原层的条件：

- $U$ 摘掉 $F_0$ 后空出 $q,a$，本来就不用 $y$；③中还不用 $b$。故 $G_0,F_0$ 均可与 $U$ 余门交换，$J$ 只用 $a,b$，与 $H$ 不冲突。③中删 $G_0$ 后 $L$ 的 $q,a$ 都空出。
- $V$ 摘掉 $H$ 后空出 $q,y$，本来就不用 $x$。③中 $K$ 只用 $q,b$，$Z$ 只用 $b,y$，都避开 $V$ 余门，$K$ 与 $E$ 可并行。$Z$ 与 $E$ 同靶，可推到 $R$，那里 $b,y$ 都空闲。②中相同检查把 $b$ 换成 $a$ 即可。③无需假设 $a$ 在 $V$ 空闲，$J$ 始终留在该层之前。
- $E$ 原本就与中间层交换。$q,a$ 不是中继端点；③中 $b\notin T$ 也不是端点。故其余中继不受影响。①②原局部费六门，改后至多四门；③原费七门，改后至多六门。三行均与 `Optimal` 矛盾。

### 逐项计入额外重叠

首先 $P\cup\{q\}\subseteq S_U\cap S_V$，所以 $m\ge3$。由①，$q,a$ 至少一个在 $L$ 忙，且二者均在 $S_U\setminus D_L$，所以 $\ell\ge5$。反转时间，从 $P\setminus Q$ 取伙伴，同理 $r\ge5$。这已给出所需的 13。进一步核对等号，可以得到 Lean 中的强界 **15**：

1. 若 $\ell=5$，则 $S_L\cap T$ 在 $D_L$ 外仅有一点 $z$，它是 $q,a$ 中的一根，另一根在 $L$ 空闲。设 $z$ 的 $L$ 伙伴为 $b$。若 $b\in D_L$，则有外接，迫使 $\ell\ge6$；若 $b\in T\setminus D_L$，又多出一点。因此 $b\notin T$。由③，$b$ 必在 $R$ 忙，故 $s\ge1$。连同 $\ell\ge6$ 的情形，恒有 $\ell+s\ge6$。
2. 若 $m=3$，中间交集恰是 $P\cup\{q\}$，故 $a$ 在 $V$ 空闲。由②，$a$ 在 $R$ 忙。它属于 $S_R\cap T$，却不属于 $D_R=X\cup Q$，因为它不在 $X$ 且 $Q\subseteq S_V$。若 $r=5$，反向应用①可知右侧唯一的额外点必在 $S_V$，与 $a$ 冲突。故 $r\ge6$。若 $m\ge4$，用 $r\ge5$ 即可。总有 $m+r\ge9$。

两项相加得 $\Omega\ge15$。第一项用到的外点 $b$ 在 $T$ 外，第二项的 $a$ 在 $T$ 内，计数没有重复。

## 6. 相同伙伴集合：$P=Q$

记 $C=X\cup Y\cup P$，共六根数据线。$U$ 在其中只配 $X,P$，$V$ 只配 $Y,P$，所以中间两层都没有跨越 $C$ 边界的门。

**没有外接不可能。** 若 $Z_L=Z_R=\varnothing$，则 $L$ 在 $C$ 内配完 $D_L$ 并闲置 $X$，$R$ 配完 $D_R$ 并闲置 $Y$。四层在 $C$ 内各有两门，另有两条中继，展开共 $8+8=16$ 门。由[六线消去定理](borrowed-six.md)，限制在 $C$ 上的作用有至多一条中继的正规形。六线上每个普通层至多三门，故新展开费至多 $4\cdot3+4=16$。这里特意核对了门数：仅凭无预算的宽度结论还不能直接调用 `Optimal`。四层在 $C$ 外的部分逐层原样并回，内外不交，作用不变，得到矛盾。

**有外接还需一次重叠。** 反转时间后可设 $Z_L\ne\varnothing$，取 $t\in Z_L$。因 $X$ 在 $L$ 空闲，$t\notin C$。第 3、4 节给出 $t\in T$ 和 $\ell\ge6$。已有 $m\ge2,r\ge4$，合计只到 12。下面证明

$$
m\ge3\quad\text{或}\quad r\ge5 .
$$

否则 $S_U\cap S_V=P$ 且 $S_R\cap T=D_R$。因此 $C$ 外每个在 $T$ 中的点恰在一个中间层忙，且在 $R$ 空闲。取 $t$ 所在的中间门，另一端记为 $j$。由中间层的封闭性，$j$ 也在 $C$ 外。

- 若该门在 $V$，两端在 $R$ 都空闲，直接把它移到 $R$。
- 若该门在 $U$，两端在 $V,R$ 都空闲，且不碰任何直连门，可越过直连门和 $V$ 移到 $R$。

两种移动均保持作用、展开门数和中继数，故新表示仍满足 `Optimal`：任何能改进新表示的方案也能改进原表示。移动只涉及 $C$ 外的线，$P$ 和 $D_L$ 不变，$L$ 未改，故 $t$ 仍是 $D_L$ 中某线的 $L$ 伙伴。现在 $t$ 在两个中间层都空闲，与对**新表示**应用第 3 节矛盾。这证明了所缺的一次重叠；它来自 $m$ 或 $r$，无需再从 $\ell$ 或 $s$ 取点。

综上，两根中继时 $\Omega\ge13$。代入 (1) 得 $2g\ge n+16+13=n+29$。

## 7. Lean 证据定位

以下声明均相对 `Q1Grover.Borrowed`。表中列出证明所用的入口和局部引理；`private` 引理按源文件内名称定位。

| 内容 | 文件与声明 |
|---|---|
| 预算量词与两个结论 | [Ambient](Q1Grover/BorrowedAmbient.lean) `Ambient.FourCost`；[One](Q1Grover/BorrowedOne.lean) `Ambient.FourCost.one_lower`；[Two](Q1Grover/BorrowedTwo.lean) `Two.overlap_min`、`Ambient.FourCost.two_lower` |
| 最小性与对称 | [Optimal](Q1Grover/BorrowedOptimal.lean) `Two.Optimal`、`Optimal.tight`、`Optimal.rev`；[GateBoundMoves](Q1Grover/BorrowedGateBoundMoves.lean) `GateBound.Tight`、`Tight.minimal`、`Tight.leftA`、`Tight.partnerA`、`Tight.partnerAV` 及 B 型；[WidthMoves](Q1Grover/BorrowedWidthMoves.lean) `Width.Minimal` |
| 展开、覆盖与式 (1) | [TwoModel](Q1Grover/BorrowedTwoModel.lean) `Two.Optimal.dual`、`Two.Overlap`、`Two.overlap_iff`、`Two.lower_of_overlap`；单根见 [One](Q1Grover/BorrowedOne.lean) 私有 `count` 及 `one_lower` 中的 `idle_reduce_cost` |
| 单根局部改写与两侧重叠 | [OneMoves](Q1Grover/BorrowedOneMoves.lean) `One.Block`、`One.Fork.swap`、`paired`、`incoming`、`outgoing`、`overlap`；[OneOverlap](Q1Grover/BorrowedOneOverlap.lean) 私有 `Hard.transpose`、`Hard.distinct` 及 `One.overlaps` |
| 保留其他中继的改写 | [TwoForkBase](Q1Grover/BorrowedTwoForkBase.lean) `Two.ForkMove.changeForm`、`detach`；[TwoFork](Q1Grover/BorrowedTwoFork.lean) `Two.fork_pair`、`fork_mate`、`fork_shared` |
| 必忙集合与外接 | [TwoSets](Q1Grover/BorrowedTwoSets.lean) `Two.partners_sub`、`mandatory_busy`、`mate_busy`、`side_card`、`exits_even` |
| 异伙伴 | [TwoExchange](Q1Grover/BorrowedTwoExchange.lean) 私有 `factor`、`finish`、`install` 及 `Two.exchange_free`、`exchange_back`、`exchange_side`；[TwoDifferent](Q1Grover/BorrowedTwoDifferent.lean) 私有 `witness`、`middle`、`flank` 及 `Two.different_strong`（15，`different` 弱化到 14，汇总时再取 13） |
| 同伙伴、有外接 | [TwoShift](Q1Grover/BorrowedTwoShift.lean) `Two.shiftVR`、`shiftUR`；[TwoOutside](Q1Grover/BorrowedTwoOutside.lean) `Two.Outside.follow`、`Two.blocked_U`、`Two.blocked_V`；[TwoLow](Q1Grover/BorrowedTwoLow.lean) `Two.outside_contact`、`open_side` |
| 同伙伴、无外接 | [TwoClosedBase](Q1Grover/BorrowedTwoClosedBase.lean) `Two.ClosedPart.split`、`extendForm`、`extendAction`；[TwoClosed](Q1Grover/BorrowedTwoClosed.lean) `Two.ClosedPart.exclude`、`Two.closed`；[Six](Q1Grover/BorrowedSix.lean) `Width.Best.six` |
