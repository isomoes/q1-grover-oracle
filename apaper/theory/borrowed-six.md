# 六根数据线：四层至多需要一根借用线

**命题。** 在[全连接、固定线号、严格归还的 CNOT 模型](borrowed-normal-form.md)中，按[四层宽度的定义](borrowed-width.md)，$w(6)\le1$。

以下给出纸上证明。两侧均为完美匹配的两循环实际上可消去全部借用线。另见[独立复算记录](../result/2026-12-18-borrowed-width/README.md)及 [144 份零借用门表](../result/2026-12-18-borrowed-width/six-resynthesis.jsonl)；证明不依赖这些搜索输出。已用 Lean 独立核验。另一份[六线证书](Q1Grover/BorrowedProfile6.lean)给出下界，故 $w(6)=1$。

## 1. 从两条中继化到两循环

由[一般宽度上界及压缩规则](borrowed-normal-form.md#5-保持四层时能压到多窄)，只需处理压缩后仍有两条中继的情形。记其直接门为 $E_i:x_i\to y_i$，$i=0,1$，记 $\bar i=1-i$。四个端点互异。排除空位和跨接后，$U$ 中两条中继的伙伴 $p_0,p_1$ 恰好用尽另两根线，$V$ 中的伙伴 $q_0,q_1$ 也是这两根线的一个排列。下表每格为一门：

| 类型 | $U$ | $V$ |
|---|---|---|
| A | $x_i\to p_i$ | $q_i\to y_i$ |
| B | $p_i\to y_i$ | $x_i\to q_i$ |

**伙伴不换。** 若有 $p_i=q_i$，则两处都相等。对 A 型，按时间排列的三门
$$
(x_i\to p_i),\ E_i,\ (p_i\to y_i)
\quad\equiv\quad (p_i\to y_i),\ (x_i\to p_i)
$$
都给出 $p_i'=p_i+x_i,\ y_i'=y_i+p_i$。B 型反转时间。两个三元组不交，替换后的两门分别排入第二、三层，首尾 $L,R$ 不动。

**伙伴交换、类型不同。** 设第 0 条为 A，第 1 条为 B。六门的源集 $\{x_0,x_1,p_1\}$ 与靶集 $\{y_0,y_1,p_0\}$ 不交，故可任意交换。保留 $L,R$，第二、三层依次取
$$
\{x_0\to p_0,\ p_1\to y_0,\ x_1\to y_1\},\qquad
\{x_0\to y_0,\ p_1\to y_1,\ x_1\to p_0\}.
$$

**伙伴交换、类型相同。** 两条 B 可反转时间化为两条 A，重新按第二层伙伴编号，最后反转所得门表。以下只处理两条 A，写
$$
U_i:x_i\to p_i,\qquad V_i:p_i\to y_{\bar i}.
$$
以 $U,V,E$ 分别表示两条同名门组成的匹配。目标按时间为
$$
L,\quad U,\quad E,\quad V,\quad R. \tag{1}
$$
$L$ 只用 $y,p$，$R$ 只用 $x,p$。若 $y_i$ 在 $L$ 空闲，把 $E_i$ 并入 $L$；若 $x_i$ 在 $R$ 空闲，把 $E_i$ 并入 $R$。它经过的门均与它交换，另一条 A 的展开位置及角色限制不变，故只需一根借用线。若 $L$ 非完美却占用两个 $y$，则它只有一门连接两个 $y$，可取四层 $L\cup U,E,V,R$。对称地，$R$ 只有一门连接两个 $x$ 时取 $L,U,E,V\cup R$。

## 2. 完美匹配的方向与转置

以下 $i,j$ 总满足 $j=\bar i$。表中一格内的逗号表示并行，层号从左至右。每侧完美匹配只有三种无向配对：同下标、交叉、同组内配对。先处理左侧的前两种。

| $L$ 的条件 | 第 1 层 | 第 2 层 | 第 3 层 | 第 4 层 |
|---|---|---|---|---|
| 同下标：$D_k$ 连接 $y_k,p_k$，$k=0,1$ | $C_0,C_1$ | $L$ | $V$ | $R$ |
| 交叉：$p_j\to y_i$，另有 $D$ 连接 $y_j,p_i$ | $D,E_i,U_j$ | $U_i,E_j$ | $V_i,x_j\to y_i$ | $R$ |

第一行中，两组独立按方向取
$$
\begin{array}{c|cc}
D_k & y_k\to p_k & p_k\to y_k\\\hline
C_k & E_k & U_k
\end{array}
$$
因为在各自三根线上 $D_k,U_k,E_k$ 等价于 $C_k,D_k$：前一种方向先把 $x_k$ 加到 $y_k$ 再一起送入 $p_k$，后一种先把 $x_k$ 加到 $p_k$ 再一起送入 $y_k$。

第二行中 $D$ 方向任意。原 $L$ 中的 $p_j\to y_i$ 与 $V_j$ 同向，两次之间 $p_j$ 只加了 $x_j$，且 $y_i$ 不作控制，故两次合为 $x_j\to y_i$。其余门只需保持 $D$ 先于 $U_i,E_j$，以及 $U_i$ 先于 $V_i$。

**右侧的对应表。** 令 $\rho(x_k)=y_k,\ \rho(y_k)=x_k,\ \rho(p_k)=p_{\bar k}$。对一层 $G$，把每门 $u\to v$ 换成 $\rho(v)\to\rho(u)$，记作 $G^\star$。反转层序并逐层取 $\star$ 就是转置后重命名，且此操作为对合。具体地，
$$
V_k^\star=U_{\bar k},\qquad E_k^\star=E_k,\qquad U_k^\star=V_{\bar k}.
$$
故 (1) 变为 $R^\star,U,E,V,L^\star$。若 $R$ 交叉配对 $x_k,p_{\bar k}$（任意方向），用上表第一行；若 $R$ 同下标配对且有 $x_i\to p_i$，用第二行，因为该门变为 $p_j\to y_i$。对变换后的问题取得四层 $G_1,G_2,G_3,G_4$ 后，原问题取 $G_4^\star,G_3^\star,G_2^\star,G_1^\star$。

## 3. 剩余四种组合

至此两侧各只剩两类：
$$
\begin{aligned}
C_L&=\{y_0\to p_1,\ y_1\to p_0\},& S_L&=\{Y,P\},\\
C_R&=\{p_0\to x_0,\ p_1\to x_1\},& S_R&=\{X,Q\}.
\end{aligned}
$$
$Y$ 连接两个 $y$，$X$ 连接两个 $x$，方向见表。$P,Q$ 各自连接两个 $p$，方向独立任取。

| $(L,R)$ 及方向 | 第 1 层 | 第 2 层 | 第 3 层 | 第 4 层 |
|---|---|---|---|---|
| $S_L,S_R$；$Y:y_i\to y_j,\ X:x_i\to x_j$ | $P,E_j$ | $Y,U$ | $X,V$ | $Q,E_i$ |
| $S_L,S_R$；$Y:y_i\to y_j,\ X:x_j\to x_i$ | $P,x_j\to y_i$ | $Y,U$ | $X,V$ | $Q,E_i$ |
| $C_L,S_R$；$X:x_j\to x_i$ | $U_i,x_j\to y_i$ | $C_L$ | $X,V$ | $Q,E$ |
| $S_L,C_R$；$Y:y_i\to y_j$ | $P,E$ | $Y,U$ | $C_R$ | $p_j\to y_i,x_i\to y_j$ |
| $C_L,C_R$ | $x_0\to y_1,y_0\to p_1$ | $E_0,y_1\to p_0,U_1$ | $p_0\to x_0,V_1,E_1$ | $x_0\to y_1,p_1\to x_1$ |

每格中各门端点互异。逐行核对作用：

1. $E_j$ 与 $Y$ 同靶，可提前；$E_i$ 与 $X$ 同源，可延后。$Y$ 与 $U$、$X$ 与 $V$ 分别不交。
2. 首层向 $y_i$ 加 $x_j$，经 $Y$ 也加到 $y_j$。末层 $E_i$ 再向 $y_i$ 加 $x_i+x_j$，净贡献正是 $E$。
3. 前两层后 $p_i'=p_i+x_i+y_j,\ p_j'=p_j+y_i+x_j$，与原 $L,U$ 相同，仅 $y_i$ 多了 $x_j$。末层 $E$ 向 $y_i,y_j$ 分别加 $x_i+x_j,x_j$，恰好抵消多出的一项。
4. 这是第三行的转置：$X^\star=Y$，$U_i^\star=V_j$，$(x_j\to y_i)^\star=x_i\to y_j$。
5. 令 $T_k=p_k+y_{\bar k}+x_k$。第二层后 $p_k$ 已为 $T_k$，两个 $y$ 均加了 $x_0$。后两层使 $x_k$ 得到 $x_k+T_k$，使 $y_0$ 得到 $y_0+x_0+T_1$，而 $y_1$ 得到 $y_1+x_0+x_1+(x_0+T_0)=y_1+x_1+T_0$，与 (1) 相同。

因此两侧完美时全部可用四层数据门实现。连同第 1 节，任意六数据线的四层实现都可压到至多一根借用线，故 $w(6)\le1$。

## 4. 形式化范围

Lean 在所有六组数据匹配中取中继数最小的表示，先由[首尾移门](Q1Grover/BorrowedResidueMoves.lean)排除外层空位。若仍有两条中继，则 [Six.half](Q1Grover/BorrowedSixPartners.lean) 给出每条的内层伙伴和必忙端点，首尾只能分别在余下四根线上完美匹配。[Six.verified](Q1Grover/BorrowedSixTables.lean) 在内核里检查第二条的两种方向、伙伴的两种排列及两端各 12 个完美匹配，共 $2\cdot2\cdot12^2=576$ 组。每组检查四层均为匹配，并把全部 64 个输入按位打包比较。首条为 B 的情况通过对两条重新编号或反转时间处理。

[Six.pack、Six.impossible、Width.Best.six](Q1Grover/BorrowedSix.lean) 把有限表放回任意环境的六根数据线上，排除最小中继数为二。核验入口为 [Q1GroverTest.BorrowedSix](Q1GroverTest/BorrowedSix.lean)。这里证明了完成六线分类所需的消去结论；Python 的 144 份门表另有独立重放。
