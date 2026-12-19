# Borrowed-qubit CNOT circuits: an evidence-linked research landscape

> **Scope.** This report now records the active project problem: the all-to-all CNOT
> component with strictly restored borrowed qubits, plus the separate directed-path
> alternative, described in the 2026-12-18 and 2026-12-19 targeted updates below and
> in the [project overview](../../README.md). Earlier broader survey sections are no
> longer retained here; only their stable paper identifiers remain in the registry and
> reading archive for citation provenance.

**Targeted updates:** P38–P95 cover component selection and follow-up work.
The [historical index](#历史文献编号) maps the earlier survey to the registry.

## 2026-12-19：R03 全连接 CNOT 的借位、直和与重复计算（P83–P95）

首篇的独立数学问题是：固定每根输入输出线，只准用全连接 CNOT，每层为有向匹配，能否借助任意初值、逐线归还的工作线减少门数或深度？**必须分开三个比较**：同一深度期限内分配工作线；不限深度时从 $M$ 扩张为 $M\oplus I_b$；将同一个 $M$ 作用于多份不同输入。后两者即使总宽度相同，目标矩阵也不同。

### 先例与证据关系

```mermaid
flowchart LR
  subgraph bounds["门数下界与等号"]
    P90["P90 2014 端点计数·预印本"] -. 相关 .-> P85["P85 2026 可逆族·预印本"]
    P89["P89 2025 加法下界·摘要"] -->|使用| P85
    P83["P83 2026 门分类·预印本"] -. 原文比较 .-> P84["P84 2026 投影消门·预印本"]
  end
  subgraph copies["不交输入和批量实现"]
    P88["P88 1975/76 布尔先例·摘要"] -. 相关 .-> P86["P86 2013/16 张量积·基线"]
    P86 -. 相关 .-> P87["P87 2013 综述·2015 补注"]
    P86 -. 相关 .-> P91["P91 2022/23 批量 Clifford·基线"]
    P91 -. 相关 .-> P92["P92 2024/26 原位累加·基线"]
  end
  subgraph thin["薄矩阵乘法"]
    P93["P93 12-12 二次秩·预印本"] -. 原文比较 .-> P94["P94 12-16 域运算·作者稿"]
    P93 -. 相关 .-> P95["P95 12-16 对偶指数·作者稿"]
  end
  P92 -. 相关 .-> P93
```

实线表示后文明确使用前文结果；虚线“原文比较”据 P84 摘要和 P94 引言 [Lee26]，虚线“相关”只表示本次归类，未验证传承关系。薄矩阵三节点均为 2026 年，按所读版本日期标记。不能从未见互引推出独立发现。

### 哪些下界能限制借位？

| 文献与定位 | 原文能推出什么 | 与本地问题的距离 |
|---|---|---|
| P83 Li、Guan，[v3](https://arxiv.org/abs/2609.04160v3) [§3 式 (20)–(27)、引理 1](https://www.alphaxiv.org/abs/2609.04160v3.md) | 记录位末写、新奇偶值首次产生已有计数先例；短电路的门被分为记录和路径两类。 | 宜先读此例理解预算取等。证明依赖归约矩阵和无辅助线条件。 |
| P84 Pavlogiannis，[v2 引理 4、定理 5](https://arxiv.org/html/2611.34138v2#Thmtheorem4) | 若图有一个最小顶点覆盖，其诱导子图含哈密顿路径，则 $B_G$ 的 XOR 成本为 $2m+\tau(G)$，CNOT 成本相等或多一门。证明用投影消门。 | 这一门的差距限于该族；判定困难性不提供任意目标的等号结构。 |
| P89 Sergeev，[俄文原刊](https://doi.org/10.4213/mzm14541)、[英译摘要](https://doi.org/10.1134/S0001434625605143) → P85 Jørgensen，[v1 引理 3.1–3.4、定理 4.1–4.2](https://arxiv.org/html/2607.22248v1#S4) | P85 定理 4.1 直接引 P89 推论 1。从一般加法下界 $5n-o(n)$ 出发，经修改与补秩，在无界维数集上得到显式可逆族 $4N-o(N)$ 的 CNOT 下界。 | 矩阵族、维数和模型均随迁移改变。不能将两系数作为同一任务的优劣比较。 |
| P90 Christofides，[v1 §§2–3 式 (5)](https://arxiv.org/html/1406.5826v1) | 按操作端点整理可交换因子，计数规范乘积；固定有限域上几乎所有矩阵需至少 $(1-o(1))n^2/\log_q n$ 次行操作。 | [本地计数](../theory/borrowed-counting.md)另处理借用宽度与同一矩阵的重复；选择目标只有一份矩阵的自由度。 |

**本地推论和条件。** [投影证书 §§1–2](../theory/borrowed-projection.md)取 $q$ 个初末完整行不同的位置和 $r$ 个互异非零标签。标签必须初投影全表缺失、终投影出现，且**每个**终值为该标签的位置均从零投影出发。按起点投影是否为零分别预留首次或末次写入，另计标签首次产生，故 $g\ge q+r$。若初末完整支撑均在所属块内，达到该界的每张表都没有跨块门。仅知门数最优，尚不能断定达到了这个证书的下界。

[P78 v1 定理 3.5、4.5、4.8](https://arxiv.org/html/2609.16208v1#S3)合并支撑与行列式计数；[定理 5.1、5.3](https://arxiv.org/html/2609.16208v1#S5)分别给置换的三类门计数和**单个长循环**最少门表的三棵树。[本地置换推论](../theory/borrowed-permutation.md)另指定把含固定点在内的 $c$ 个循环合成 $s$ 个非空组，要求交互图分量恰为这些组，才得到不限层纯 CNOT 最少 $3(n-c)+2(c-s)$ 门。这个公式不能直接署给定理 5.3。

### 重复直和能否共享计算？

| 起点 | 任务与可比边界 |
|---|---|
| P88 Paul，[Cornell TR75-215，1975-10 摘要](https://hdl.handle.net/1813/6996)、[1976 刊版](https://doi.org/10.1016/0304-3975%2876%2990089-X) | 对任意正 $\varepsilon$，可有任意复杂的布尔函数满足 $C(f\times f)\le(1+\varepsilon)C(f)$。一般布尔复杂度不能代替可逆线性门数。 |
| P86 Find 等，[v2 §3.1 式 (2)–(3)](https://arxiv.org/html/1304.0513v2#S3.SS1)、[JCSS 2016](https://doi.org/10.1016/j.jcss.2016.01.001)；P87 Jukna、Sergeev，[2013 综述](https://doi.org/10.1561/0400000063) | 建议从 P86 的列展开读起：$X\mapsto AX$ 就是 $I\otimes A$。单调 OR、SUM 的分块论证依赖无抵消。一般 XOR 的反例另引 [2015-05-22 网页](https://web.vu.lt/mif/s.jukna/Knizka/comment3.html)：对高复杂度 $A$，快速矩阵乘法比逐列相加便宜。网页将观察归给 Igor；不倒填至综述正文。 |
| P91 Kretschmer，[v2 §5](https://arxiv.org/pdf/2212.14399v2)、[TQC 2023](https://doi.org/10.4230/LIPIcs.TQC.2023.10) | 作者在允许非 Clifford 门时给出 $n$ 份 $n$ 比特 Clifford 的 $O(n^\omega)$ 批量论证。展示的 $U_M$ 与 $U_{M^{-1}}$ 转换从零寄存器出发。 |
| P92 Dumas、Grenet，[v3 §4.1](https://arxiv.org/html/2307.12712v3#S4.SS1)、[ISSAC 2024](https://doi.org/10.1145/3666000.3669671) | $C\mathrel{+}=AB$ 用七次递归和十八次分块加法。初值非零的累加器仍占空间；直接覆盖输入还需说明恢复过程。扩展稿 [2302.13600v7，2025-11-06](https://arxiv.org/abs/2302.13600v7) 对应 [JSC 134 (2026) 102523](https://doi.org/10.1016/j.jsc.2025.102523)。v7 备注所指的 [v6](https://arxiv.org/abs/2302.13600v6) 实题为 *In-place fast polynomial modular remainder*；该号 v1–v6 的日期不移用到矩阵乘加稿。 |

**本地四层结论。** [四层直和分解](../theory/borrowed-factorization.md)先抽出行、列均为恒等的独立线。至多三层可直接删跨块门；四层要先把独立线分配给各核心，再消去跨块返回路径。因而四层最少门数是在总宽度约束下对各块成本之和取最小值，每张最优表服从相应分块。[五线分离族](../theory/borrowed-direct-sum.md)对每张可行表另有独占结论。不能撤掉深度条件后仍断言逐块可加。[P81 v2 猜想 2](https://arxiv.org/html/2503.01467v2#Thmconjecture2)比较 $g_0(M)$ 和 $g_0(M\oplus I_b)$；即便代入重复直和，也没有比较 $g_0(M^{\oplus r})$ 与 $r g_0(M)$。本次未解决该猜想。

### 薄矩阵结果能否直接折成 CNOT？

| 所读稿本 | 同一形状下应核对的成本 |
|---|---|
| P93 Lee，[2026-12-12 v2 定理 1.1](https://arxiv.org/html/2612.07975v2) | 任意域，固定 $0\le\alpha<2/(5\log_2 5)$，形状 $\langle N,N,\lfloor N^\alpha\rfloor\rangle$ 的双线性秩为 $\Theta_\alpha(N^2)$。秩只计乘积项。 |
| P94 Uznański，[12-16 署期，12-17 公开的固定源码，定理 1.1](https://raw.githubusercontent.com/izulin/thinmatmul/e922bf6c181bb0025560e58036aafc817cf1a327/main.tex) | 固定 $0\le\beta<1/2$，任意域上 $\langle N,N,N^\beta\rangle$ 总域运算 $O_\beta(N^2)$，乘积至多 $N^2+O_\beta(N^{2-\lambda})$，其中 $\lambda>0$。脚注所述更早提交不作公开日期。 |
| P95 Moschetti、Vassilevska Williams，[12-16 MIT 作者稿](https://people.csail.mit.edu/virgi/Rectangular_Matrix_Multiplication.pdf)（[文本转换](https://r.jina.ai/https://people.csail.mit.edu/virgi/Rectangular_Matrix_Multiplication.pdf)，无正式版本号） | 定理 1.1 在 $\kappa<\alpha_F$ 给近首项秩；1.3 对固定 $0\le\kappa<1/2$ 给跨域构造。10.1 对 $a,b>0,c\ge0$ 要求存在 $\beta>c$ 使 $\omega_F(a,\beta,b)=a+b$，才对 $(a,c,b)$ 及其置换同时给出 $O(n^{a+b})$ 总算术门和 $n^{a+b}+O(n^{a+b-\delta'})$ 乘积上界。 |

P94、P95 在固定薄维指数小于 $1/2$ 时均值得比较；没有同条件的逐位可逆门数排名。**本地换算**：[P67 Tamiya 定理 4.8 式 (4.13)](https://arxiv.org/html/2612.11583v1)给平衡寄存器加法的深度。两个寄存器各宽 $m$ 时，每层至多 $m$ 门，故剪切 $(x,y)\mapsto(x,y+Kx)$ 至多用 $(1+o(1))m^2/\log_2m$ 门。该推论只处理剪切。压位字操作、域运算或双线性秩均不能按一比一计作 CNOT。[本地薄秩推导](../theory/borrowed-thin-rank.md)明确沿用 P94 的布局方法。**纯 CNOT、零附加线、覆盖原输入的重复副本上界仅列为本地理论研究**；须另证逐位实现、临时值恢复及总门数，此处不把它列作外部定理或已验证实现。

**查新范围。** 近期窗口为 2024-12-19 至 2026-12-19，历史先例另溯。aPaper arXiv 的 `"CNOT" AND "direct sum"` 与 `"CNOT" AND "borrowed ancilla"` 均零命中，`"thin matrix multiplication"` 仅返回不相关的 2601.07839；aPaper DBLP `direct sum Boolean complexity` 调用失败。故按 P84 摘要、P85 [11,15]、P94 [Lee26] 和指定作者稿追查，交叉核对 arXiv、Crossref、Cornell 与出版社记录。P83 官方 HTML 截断，改用同版 alphaXiv；P87 综述仅核元数据，P88、P89 只核摘要层次，其余为选段。未穷尽引文、未判定优先权，未复跑算例或形式验证。各稿本和证据位置见 [登记表](papers.json)，引用键见 [BibTeX](references.bib)。

## 2026-12-19：R03 线路置换的门数、深度与拓扑

**固定输入输出线号后，至多五层的门表必须具有什么结构？** 本次仅补查抽象线路置换，新增 P77–P82，独立于下文历史窗口。[P72 定义 2.3–2.4](https://arxiv.org/pdf/2408.07898v1#page=2)要求每层 CNOT 的端点互不相交。这里的借用指在所有输入上实现 $P\oplus I_b$，逐线恢复任意初值。先读 P72 的门数证明，再看 P82 对输出自由度的区分。下表按原文选段归纳；未运行论文作者的程序。P72 的技术定位均据预印本，期刊版仅核到摘要和出版信息。

| 工作与版本 | 核到的结论 | 比较边界 |
|---|---|---|
| P80 Marc Bataille，[2020 v3 §5.1](https://arxiv.org/html/2009.13247v3#Thmtheo12)，[QIP 2022](https://doi.org/10.1007/s11128-022-03577-8) | 命题 12 给 $3(n-c)$ 门构造，$c$ 含固定点；猜想 13 提出最优性，核至五线。[v1](https://arxiv.org/html/2009.13247v1#Thmtheo13) 和 [v2](https://arxiv.org/html/2009.13247v2#Thmtheo13) 已有相同结论，编号分别为命题 13、猜想 14。 | P72 v1 引文 [17]；一般等式见 P72 定理 5.6。 |
| P79 Junchi Liu 等，[2024-06-03 v1 定理 7](https://arxiv.org/html/2406.01350v1#Thmdefinition7)、[表 2](https://arxiv.org/html/2406.01350v1#S3.T2) | 三线 $(123)$ 恰需六个 CNOT，作者列出 90 份图、30 类。[本地独立计数](../result/2026-12-18-borrowed-permutation/README.md#运行和控制)相符。 | P72 引文 [15]。三线每层至多一门；增加固定点后这一步推理失效。仅核到预印本。 |
| P81 Jens Emil Christensen 等，[2025 v2 定理 5.1](https://arxiv.org/html/2503.01467v2#S5.Thmtheorem1)，[RC 2025](https://doi.org/10.1007/978-3-031-97063-4_6) | 把[置换门数猜想](https://arxiv.org/html/2503.01467v2#Thmconjecture1)归约到同宽度的单个长循环。[§6](https://arxiv.org/html/2503.01467v2#S6.p6)核至 $n\le8$；八循环的双向搜索距离 12 和 9 按单门计。 | 追加换位来合并循环的归约已见 [P72 v1 定理 5.6 的证明](https://arxiv.org/pdf/2408.07898v1#page=9)。P81 的恒等扩张猜想另见下文。 |
| P77 Bohan Zhang，[Quantum Reports，2026-06-22](https://www.mdpi.com/2624-960X/8/2/55) | 引文 [8–10] 分别为 P72、P79、P80。作者借二元影子把纯 CNOT 门数结论推广到允许任意单比特酉门的模型。 | 该推广依赖定理 2 的复合法则，有下列反例；不作为已证下界。 |
| P78 Søren Fuglede Jørgensen，[2026-09-14 v1 定理 5.1](https://arxiv.org/html/2609.16208v1#S5.Thmthm1) | 扩展 P72 [11] 的 link–middle–cut 方法。无辅助线、固定置换、允许单比特 Clifford 门时，三类各至少 $n-c$ 个 CNOT。 | [评注 5.2](https://arxiv.org/html/2609.16208v1#S5.Thmthm2)、[命题 A.4](https://arxiv.org/html/2609.16208v1#A1.Thmthm4)：两个同向 CNOT 夹 $H\otimes H$ 不具有 P77 [40] 定理 2 所要求的恒等影子。反例针对复合法则，不能推翻最终门数等式。 |
| P82 Irfansha Shaik、Jaco van de Pol，[2024 v1](https://arxiv.org/abs/2408.04349v1)，[ECAI 2024 首页、§3.1 定义 2、4](https://pure.au.dk/ws/files/452874949/FAIA-392-FAIA240993.pdf) | S 固定目标矩阵，W 允许免费重排输出（原文的列）。两种等价关系各可附加布局限制 R。 | W 下纯输出置换可由重标号吸收。比较物理换位时须固定矩阵，并说明允许的边及方向。 |

**恒等扩张的量词。** [P81 v2 猜想 2](https://arxiv.org/html/2503.01467v2#Thmconjecture2)提出：对任意 $b\le a$、$M\in GL(b,2)$，有 $\delta(M)=\delta(\phi_{b,a}(M))$。这里的 b 是原矩阵宽度，[嵌入](https://arxiv.org/html/2503.01467v2#S4.SS2.p2)为 $M\oplus I_{a-b}$，$\delta$ 是**不限深度的最少门数**。紧随其后的 $b\ge2d$ 属于较弱的轨道双射结论。无论是[借线省层](../theory/borrowed-minimum.md)，还是[给定四层期限再比较门数](../theory/borrowed-tradeoff.md)，都需要和这项猜想分开讨论。

**门数能推出哪些深度？** [P72 v1，第 9 页](https://arxiv.org/pdf/2408.07898v1#page=9)推论 5.5 明列无额外线、$n\ge7$ 的单个 $n$ 循环恰需六层，此时所有 n 线置换的最坏深度也为六。由定理 5.6 和 [P68 命题 1.3](https://arxiv.org/html/quant-ph/9804034v2#S1) 的全连接上界，本次直接推得
$\lceil 3(n-1)/\lfloor n/2\rfloor\rceil\le d\le6$（$n\ge2$）。因此三、五循环也恰为六层；四、六循环仅由此得 $5\le d\le6$。[吴限等《可逆电路综合与优化的若干研究进展》§4.2](https://www.researching.cn/ArticlePdf/m00033/2024/41/4/565.pdf)亦述六层上界。加 $b$ 个固定点后，$3((n+b)-(c+b))=3(n-c)$ 不变，每层容量却可增至 $\lfloor(n+b)/2\rfloor$。

**拓扑改变了什么？** 路径反序方面，[P59 v1 定理 5.3](https://arxiv.org/html/quant-ph/0701194v1#S5.Thmtheorem3)给 $n\ge3$ 的解析下界 $2n+1$ 层。[定理 5.1](https://arxiv.org/html/quant-ph/0701194v1#S5.Thmtheorem1)构造用 $2n+2$ 层，[§5.2 首段](https://arxiv.org/html/quant-ph/0701194v1#S5.SS2.p1)报告计算核实了 $2\le n\le6$ 的最优性。特别地，三线路径反序恰好是换两端、恢复中线，最少八层八门。这一特例早于 [P76 图 2](https://arxiv.org/html/2610.37045v1#S3.F2)。

对距离 $r>1$ 的单次远程换位，[P59 定理 3.1](https://arxiv.org/html/quant-ph/0701194v1#S3.Thmtheorem1)在 $n=r+1$ 个路径点上用 $6n-9=6r-3$ 门；[P76 v1 定理 3.1](https://arxiv.org/html/2610.37045v1#S3.Thmtheorem1)在静态无向图上沿最短路径给出 $6r-4$ **门**的上界。P76 的穷举限于作者考察的至多五点拓扑，一般最优性仍为猜想。这项门数改进不能直接推出深度改进，也没有给出时变有向图上的判据。

**本地结论与优先权。** [全连接分类](../theory/borrowed-permutation.md)为恒等 0 层、非平凡对合 3 层、其余 6 层，对任意严格借用宽度成立。[五时隙判据](../theory/Q1Grover/Swap/Feasibility.lean)更强：至多五层可行当且仅当目标为对合，且每对换位都能在三个递增时隙沿该对线路交替方向用门。对任一实现取其实际门为许可集，即可**只删门**，保留各对原时隙、原方向的三门。静态图要求每对双向直连；保持旧边许可不变时，增加固定点无益。[六层反例](../theory/Q1Grover/Swap/Boundary.lean)：双向四环无需对角边即可交换两对对顶点；单向三角形借第三点即可交换原本无法交换的一对。

[P72 引理 4.8](https://arxiv.org/pdf/2408.07898v1#page=7)已使用 $M\wedge M^{-T}$ 的逐项交集。[问题 8.4](https://arxiv.org/pdf/2408.07898v1#page=11)原文为 “Is it possible to extend our methods to circuits with ancillae, topological constraints, or one-qubit gates such as T gates and Hadamard gates?” 此处仅讨论纯 CNOT 置换的浅层结构，不主张首创交集或解决整个问题。此前 [OpenAlex 前向查询](https://api.openalex.org/works?filter=cites:W4412097976)返回九项；aPaper arXiv 的借用位、置换和深度组合检索部分无返回，题名检索补查 P78、P81、P82。所核选段未见同条件的五层删门判据，索引覆盖和版本核查有限，优先权未定。

## 2026-12-18：首篇组件选型

**复议结论。** [七项候选对照与选择](../synthesis/component-choice-2026-12-18.md)首选全连接 CNOT 线性变换：严格归还的借用位最早能在哪个深度节省一层？最少需要几根数据线？在首次有效深度，第 k 根借用位至少要配多少门才可能有用？先读 P47 的三层零态正规形、P65 的借用位中继，再用 P71 和 P64 确定哪些渐近结论已有。单向链转作独立备选。P38–P76 是定向补充，原核心图与历史截止日不变。

### R03：严格归还的借用位何时能省一层？

固定线号、全连接、每层仅含互不共享线路的 CNOT。比较在 n 根线上实现可逆二元矩阵 M，和在 n+b 根线上实现 $\operatorname{diag}(M,I_b)$。后者必须接受所有借用初值并逐线恢复。下面按能排除哪种新意分组。

| 最近先例 | 原文证据 | 与本地问题的关系 |
|---|---|---|
| P47 Qin 等，2026-11-30 v1 | [引理 4.1、推论 4.2、例 4.3](https://arxiv.org/html/2611.40889v1#S4.Thmtheorem1)给出**零态**辅助位的三层正规形、$\lfloor n/3\rfloor$ 饱和界和一个五数据线的 4→3 例子。[§7](https://arxiv.org/html/2611.40889v1#S7)另列借用位。 | 最接近的精确结果。[本地复核](../result/2026-12-18-borrowed-depth/README.md)重得 81、4,211、123,781 个一至三层矩阵；用该例门表改传未知借用位会影响数据。相同宽度数字出现在两种问题中，原文三层的证明按两叶星计数。 |
| P65 Li 等，[2025 年 v1 引理 8 式 (11)](https://arxiv.org/html/2508.14470v1#Thmlemma8)、[2026 年 v2 式 (10)](https://arxiv.org/html/2508.14470v2#Thmlemma8) | 对二部 CNOT 网络的每条选中边分配一根 dirty ancilla，按两种门交替执行四段。 | 单边取正反方向的时间顺序正好给出[本地两种中继](../theory/borrowed-normal-form.md#3-四层正规形及其逆构造)。四次操作已有先例。多边时各段通常包含多层；原文没有从任意四层电路推出所有有效借用线必然如此使用。 |
| P64 Folkertsma 等，2026-09-30 v1 | [定义 5](https://arxiv.org/html/2609.40144v1#Thmdefinition5)、[定理 12](https://arxiv.org/html/2609.40144v1#Thmtheorem12)：任意可逆二元矩阵，用 $O(sn)$ 根催化工作位、$O(n/(s\log n))$ 层纯 CNOT 实现，$1\le s\le n/\log^2 n$ 为整数，工作态原样归还。 | 与这里的未知态接口匹配。作者证明了随规模变化的权衡，不能从渐近常数读出三层或四层的精确界。 |
| P66 Du、Cheng、Ma，2026-09-06 v1 | [补充材料引理 S17、式 (217)](https://arxiv.org/html/2609.06528v1#Thmlemma17)：有界扇入扇出的 XOR 网络，g 门、d 层、q 输出，用 $O(q+g)$ 催化位、$O(d)$ 深度做目标加法。 | 输入保留，目标加上函数值。原位变换和额外的一层代价另需推理。 |
| P67 Tamiya，2026-12-07 v1 | [§2、定理 3.1](https://arxiv.org/html/2612.11583v1#S3.Thmtheorem1)：纯 CNOT 的 n 线最坏深度为 $(2+o(1))n/\log_2 n$。 | 用 $D_{\mathrm{CNOT}}$ 一项；题名系数 4 对应完整 Clifford 类。 |
| P71 Jiang 等，[SODA 2020](https://doi.org/10.1137/1.9781611975994.13)，2022 年 v3 | [定理 1.1、1.3](https://ar5iv.labs.arxiv.org/html/1907.05087v3#S1.Thmtheorem1)给出用 m 根零态辅助线时渐近匹配的空间和深度界。[引理 4.2](https://ar5iv.labs.arxiv.org/html/1907.05087v3#S4.Thmtheorem2)的加法电路中，工作位恢复，目标块行是 $(M,I,*)$。 | 该行表示输出 $Mx+y+*a$，未知初值 a 可能影响目标。仅核对工作位恢复会漏掉这个问题。[P64 §4.2、引理 9–10](https://arxiv.org/html/2609.40144v1#Thmtheorem9)专门处理了这一项。 |
| P72 Bu、Fan、Joo，[QIP 2025](https://link.springer.com/article/10.1007/s11128-025-04831-5) | [预印本 v1 第 9 页](https://arxiv.org/pdf/2408.07898v1#page=9)的定理 5.6 给出有 c 个循环的 n 线置换最少 $3(n-c)$ 个 CNOT；推论 5.5 证明 $n\ge7$ 时单个 n 循环最优深度恰为六。 | 追加核对了 PDF。推论用每层容量和 P68 的构造，未给任意数量借用位下的小矩阵分类。 |

**为什么不能把“一根借用位也能节省深度”作为主要新意？** 在 P64 取 $s=\lfloor n/\log^2 n\rfloor$，得到所有足够大规模矩阵的 $O(\log n)$ 深度上界。无辅助线时，[P71 定理 1.3](https://ar5iv.labs.arxiv.org/html/1907.05087v3#S1.Thmtheorem3)取 $m=0$ 就有 $\Omega(n/\log n)$ 的最坏深度下界，P67 进一步确定了主项系数。取一个确能节省深度的 M，令 k 为使 $d_k(M)<d_0(M)$ 的最小值，把前 k−1 根借用位并入新的数据接口 $N=\operatorname{diag}(M,I_{k-1})$。则 $d_1(N)=d_k(M)<d_{k-1}(M)=d_0(N)$。这一步由已有结果直接推出，没有限定 N 的规模或首次有效深度。

**精确结果的边界。** [本地证明](../theory/borrowed-normal-form.md)先用一根借用位非零的输入固定第四层，再用第一层后各坐标的独立性固定第三层。它覆盖全部四层匹配电路，包括借用位相互作用的情况。三层以内直接删门的结论也可由 P47 的必要性证明稍加推理得到。引用 P47 [定理 1.2](https://arxiv.org/html/2611.40889v1#S1.Thmtheorem2)中辅助位数量取零的情况，还可推出纯借用位的三层判定同样 NP 完全：在给定或不限借用预算时，可行集合都等于无辅助位的集合。这一直接推论不单列为原创贡献。

**固定门数的比较。** [本地联合界](../theory/borrowed-budgets.md#1-精确门槛)判断的是整个可行集合是否严格扩大。例如 n=9 时，四层第 2 根借用位在 19 门才开始有用。证明须排除所有 18 门以下及恰好 18 门的候选，再给出 19 门且确实需要两根的实例。P47 的零态三层判据不约束这些候选；P64 的渐近上界隐去了常数；P57 的特定族门数等式和 P72 的置换最小门数都没有四层时限。此结果也没有判定任意指定矩阵在四层内是否可行，P47 §7 中关于四层决策复杂性的问题仍需另证。

**历史和用词。** P68 Moore、Nilsson 的[早稿 v2 定义 0.2、命题 1.3](https://arxiv.org/html/quant-ph/9804034v2#S1)给出置换使用 n 个初末为零的辅助位时四层、无辅助位时六层的构造上界；后续[工作论文](https://ideas.repec.org/p/wop/safiwp/98-08-070.html)和[期刊版](https://doi.org/10.1137/S0097539799355053)以新题名登记。P70 Xu 在 [2015 年学位论文定义 3](https://arxiv.org/html/1506.03777v1#ThmDef3)明确定义 borrowed bit。P69 Boykett 在 [RC 2020，预印本 §2](https://arxiv.org/html/2002.02899v1#S2)研究 $f\oplus i_1\in C\Rightarrow f\in C$ 的借用闭包，但其对象要求对复合封闭，固定层数的可达集合一般不满足该条件。

**小宽度的深度表能否判定最小规模？** [本地不改善定理](../theory/borrowed-minimum.md)量化所有深度和任意多根严格归还的借用线。三、四线上分别有 2、234 个可逆矩阵无借用时需要六层，必须排除它们借线后降到五层的可能。下列资料使用了不同的分类或资源约束。

| 工作 | 原文定位与核对结果 |
|---|---|
| P73 Webster 等，[Quantum 2026](https://quantum-journal.org/papers/q-2026-09-21-2212/) | [v3 §2.4、表 1](https://arxiv.org/html/2503.14660v3#S2.T1)和[附录 C 表 8](https://arxiv.org/html/2503.14660v3#A3)也逐层扩展匹配，但允许**分别**置换行、列以及转置、求逆。四线 27 类、五线 284 类；置换矩阵和单位阵同类。本地只同时重标输入与输出，四线有 336 类，三循环仍需执行。 |
| P74 Goubault de Brugière、Martiel，[ACM TQC 2025](https://dl.acm.org/doi/10.1145/3700884) | [v1 §4.1](https://arxiv.org/html/2303.07302v1#S4.SS1)和[表 2](https://arxiv.org/html/2303.07302v1#S4.T2)枚举两项分块消元任务的约化算子。零距离时允许任意可逆上块或可逆对角块；[§4.3.3](https://arxiv.org/html/2303.07302v1#S4.SS3.SSS3)再讨论块内综合。 |
| P75 Faro 等，[ICTCS 2024](https://ceur-ws.org/Vol-3811/paper270.pdf#page=9) | §3.2 展开 P68 的反射构造；图 1、引理 3.11 是两层 SWAP 及其六层 CNOT 展开。命题 3.14 把不交循环并行执行。这里取构造思路，不依赖伪代码的下标或据此判定深度下界。 |
| P76 Lizzio Bosco 等，[AIQxQIA 2026 日程](https://aiqxqia2026.cnr.it/program) | [v1 §2.1](https://arxiv.org/html/2610.37045v1#S2.SS1)明确采用 P75 的构造。[§3](https://arxiv.org/html/2610.37045v1#S3)对至多五根线的受限拓扑穷举换位所需的 CNOT **门数**。 |

**置换门数能推出多强的深度下界？** [P72 定义 2.3–2.4](https://arxiv.org/pdf/2408.07898v1#page=2)的并行层是同一种有向匹配。给一个 n 线置换再添 b 个固定点，定理 5.6 的最少门数保持 $3(n-c)$，每层容量却变为 $\lfloor(n+b)/2\rfloor$。取 $b=0$，三循环用门数已经能推出六层，四循环只得到至少五层；增加 b 还会削弱这个下界。第 7 节和附录 A 的小矩阵分布也按门数统计。上述查证更新了此前仅核引言的范围。

```mermaid
flowchart LR
  P68["P68 · 1998/2001 · 零态并行化"] -.- P47["P47 · 2026 · 零态三层 · 预印本"]
  P68 -->|"使用六层上界"| P72["P72 · 2025 · 置换门数与长循环深度"]
  P68 -->|"展开反射构造"| P75["P75 · 2024 · 两层交换"] -->|"用作基线"| P76["P76 · 2026 · 受限拓扑门数"]
  P71["P71 · 2020 · 零态空间与深度"] -->|"使用并行加法"| P64
  P65["P65 · 2025 · 四段借用中继 · 预印本"] -. "比较工作空间" .-> P64["P64 · 2026 · 催化深度权衡 · 预印本"]
  P66["P66 · 2026 · 催化 XOR · 预印本"] -. "比较任务" .-> P64
  P64 -.- P67["P67 · 2026 · 无辅助位最坏深度 · 预印本"]
```

实线依据 [P64 引理 9 引用 P71 引理 4.2](https://arxiv.org/html/2609.40144v1#Thmtheorem9)及表内 P72、P75、P76 的构造引用。无箭头虚线只表示主题相关，带箭头虚线表示 [P64 §1.2 引文 29、17](https://arxiv.org/html/2609.40144v1#S1.SS2.SSS0.Px2.p4)明确比较前作。P64 引用 P65 旧版四人署名；P65 新版六人署名，[v2 引理 9](https://arxiv.org/html/2508.14470v2#Thmlemma9)增加了可化为 Jordan 标准形的条件。一般矩阵上界使用 P64 定理 12。

**查新限制。** 近期窗截至 2026-12-18。补查 catalytic、borrowed、dirty、并行消元、XOR、借用闭包、size–depth、space–depth、linear reversible 等术语及 P47 后续。另筛查了[零态辅助线](https://arxiv.org/html/1910.14478v4#S2.p4)、[无辅助线门数](https://arxiv.org/html/2609.16208v1)和[免费辅助线下的门数困难性](https://arxiv.org/html/2611.34138v2#Thmtheorem5)。aPaper arXiv 的 `CNOT` 与 `catalytic` 联查漏掉了用题名可找到的 P64。DBLP 工具报错，Scholar 部分查询无结果，Crossref 和 Semantic Scholar 部分查询限流，近期引文索引可能滞后。核过的是所列版本和选段，不能据此认定优先权。

### R03：已有结果能否直接决定混排的最少门数？

距离 d 表示端点之间有 d 条边。`Z`、`P`、`D` 分别表示初末零态、初末加态、任意且严格归还的借用态。比较条件为固定线号、无额外线、仅向右的相邻 CNOT、精确的端点操作及归还。下表均是原文选段所支持的范围。出版身份、原题、作者、版本与可核对位置见[共享记录](papers.json)和[书目](references.bib)。

| 直接先例 | 原文贡献及条件 | 对选题的限制 |
|---|---|---|
| P62 Rahman、Dueck，[2012 年报告，2015 年 v1 §3.1](https://arxiv.org/html/1508.05430v1#S3.SS1) | Model-1 中 k 为控制和目标之间的线数，k≥1 时给出 4k 门的近邻构造。 | k=d−1。与 P61 同数值的上界更早已有，未核实两文间的继承关系。§5 的最优枚举限于三根线。 |
| P61 Nash 等，[2019 首稿](https://arxiv.org/html/1904.01972v1#S2.F1)、[2020 年 v3 图 1(b)](https://arxiv.org/html/1904.01972v3#S2.F1) | 距离 d>1，给出 4(d−1) 门的原位多跳模板。 | P38 在 §3 命题 3.1 之前明示采用其构造，并给出下界。应分开引用。 |
| P38 Kang，2023 [RSI 报告，命题 3.1、附录 A](https://math.mit.edu/documents/rsi/2023KangY.pdf) | n>2 根线的单向路径对完整输入实现首尾 CNOT，最少 4(n−2) 门。附录 A.1–A.2 给出每条边次数为偶数、内边大于 2。 | 取 n=d+1 即全 D。内边至少 4；提取文本最后的 `>4` 与上文及总式不符。该偶数论证依赖指定完整矩阵，混合输入输出承诺会释放部分矩阵元。 |
| P39 Goubault de Brugière 等，[RC 2020 图 5](https://link.springer.com/chapter/10.1007/978-3-030-52482-1_11#Fig5)；[2022 扩展版 §4.1.1，式 (4)、图 7](https://arxiv.org/html/2201.06457v1#S4.F7) | 目标加上端点和所选中间项。选取全部 k 个中间项用 2k+1 门，每删一项另加 2，最近目标的一项只加 1。 | **本地代入：** 取 k=d−1，纳入所有 Z、排除 q 个 D，得到 $2d-1+2q-[\text{末根为 D}]$ 门的上界。直接覆盖 Z/D 构造的单位权数值。 |
| P40 Bäumer 等，[PRX Quantum 2024，v2 附录 B，Circuit Ia](https://arxiv.org/html/2308.13065v2#A2.SS1) | 讨论动态方案时也给出幺正对照：n 个零态辅助位，2n+1 个 CNOT，复原辅助位。 | 等于全 Z 的 2d−1 门，需区分门数与空闲时间。 |
| P41 Bäumer、Woerner，[2024 首稿，2025 发表，附录 A 图 9(b)](https://arxiv.org/html/2408.03064v1#A1.F9) | 跳过一个任意位用四门；给定零态或加态可以少用一门。 | 已有单线节省，不能由此逐条相加推出混合链的最优值。 |
| P54 Perkkola 等，[2026-07-26 预印本 v3，式 (11)](https://arxiv.org/html/2604.23777v3#S3.E11)；P46 Tserkis 等，[2026 发表，v2 表 I、§III.2](https://arxiv.org/html/2511.13256v2#S3.SS2) | P54 按路径距离给出通用阶梯构造的 4d−4（d>1）或 1 门；P46 以全零中继和两段阶梯为远程门例，比较酉与测量辅助阶梯。 | 近期综合与深度研究仍用这些模板。允许测量、反馈或扩大宽度的深度不在本地门数比较范围内。 |

**相近表述也要查。** 对一份纯 CNOT 门表，仅约束其二元矩阵的非 P 行、非 Z 列就能表达本地任务。未受约束的行列使得完整矩阵的最优分解不能直接给出混排下界。另有以下交叉方向：

| 邻近问题 | 核过的证据 | 如何区分 |
|---|---|---|
| 中心相遇再撤销 | P59 Kutin 等，[CJTCS 2007，v1 定理 2.1、图 2](https://arxiv.org/html/quant-ph/0701194v1#S2) | 双向相邻加法，n 根任意输入线，4n−7 门。令 n=3、k=2，图 2 的准备循环给出 `1→0, 0→1`（从 0 编号），再执行 `1→2` 并撤销，正是[方向反例](../theory/path-cx.md#5-手算边界与最容易误判的情形)。此处用已有电路对照逐边价格。 |
| 相对 P59 少一门 | P63 Zindorf、Bose，[2025 年预印本 v2 附录 A 单控制例、引文 64](https://arxiv.org/html/2506.00695v2#A1.p22) | 部分交换后剩三根线，末段以四门替代五门。按 k 根线、d=k−1 换算，P59 的 4k−7 减一正好是 4(d−1)。这与 P38 的全 D 门数相容，门集和深度目标有别。 |
| 移动两端后选模板 | P60 Niemann 等，[DSD 2021，作者稿 §IV–VI](https://agra.informatik.uni-bremen.de/doc/konf/2021_DSD_CNOTs_remote_gates.pdf) | X、W、WX 都要求复原，枚举最短路径与模板参数。W 直接采用 P61；部分交换和用 H 换向超出本地门集。模板内最优无法单独排除另一份合法门表。 |
| 树上生成奇偶和 | P42 Martiel 等，[Quantum 2022，算法 2–3](https://arxiv.org/html/2012.09663v4#algorithm2)；P43 Vandaele 等，[2022，v1 §4.1、图 6、算法 2](https://arxiv.org/pdf/2104.00934v1) | 前者给树上扇入扇出，后者在固定树上生成奇偶和的成本为 $2\lvert V_T\rvert-\lvert S\rvert-1$。要核对是否允许剩余线性变换，单次生成与完整归还的计费边界不同。 |
| CSS 编码等距映射 | P44 Peham 等，[2026-05-14 预印本 v1，§III.2 式 (8)](https://arxiv.org/html/2605.15266v1#S3.SS2)、[附录 B.2–B.3](https://arxiv.org/html/2605.15266v1#A2.SS2) | 校验矩阵与逻辑算子可把零态、加态和数据共同纳入约束；作者也讨论了给定门数和深度的精确综合。矩阵化本身已有先例。还须检查固定单向生成元和逐边预算是否已有一般解。 |
| 子序列计数 | P45 Teh，[2016，v1 定义 2.2、定理 2.3](https://arxiv.org/html/1506.06476v1#S2.Thmtheorem3) | 按执行顺序把边号写成单词，矩阵转置后，元素是对应连续字母段作为子序列出现的次数模二。原文列出整数计数；本地只固定部分奇偶性并优化各字母次数。 |
| 辅助系统单次访问 | P55 Lamata 等，[PRL 2008，定理 1](https://arxiv.org/html/0711.3652v2) | 顺次访问各位后解耦的模型有纠缠酉障碍。这里允许重访各边，不能直接移用该定理作任意门表下界。 |
| 线性近邻链上的并行扫描 | P56 Xu 等，[2026-12-15 预印本 v1，§III-B 定理 2](https://arxiv.org/html/2612.25005v1#S3.SS2) | 该构造在链上放置若干零态位并归还，目标是让所有二体奇偶和依次出现，允许数据次序颠倒。层数上界与单个固定端点门的计数不直接可比。 |
| 方向和基变换 | P58 Cowtan 等，[TQC 2019，v2 图 7](https://arxiv.org/html/1902.08091v2#S2.F7) | 两端前后各加一次 H 可以反转 CNOT。因 H 还可交换零态与加态，只限制芯片耦合方向不足以推出顺序效应。[本地反例](../theory/path-cx.md#5-手算边界与最容易误判的情形)说明允许逆向 CNOT 已会改变逐边最小向量。 |

**目前可区分的命题。** P38 的内边论证利用完整矩阵的次对角元奇偶性，再排除两次跨越。混排后某些次对角元自由，正确电路也可能有奇数次跨越。[本地证明](../theory/path-cx.md)在少于右界时，由至多三次发送的子集异或，找到一次对所有合法输入都只发送控制值的门。对该时刻前后分别计数，推出其左侧所有边的联合约束。`PPZZ` 的最小向量为 (1,2,4,4,2) 与 (2,4,4,2,1)，单边下界加“至多一条边只用一次”仍少算两门。这个结论已有[本地证明与搜索证据](../result/2026-12-18-path-cx/README.md)，优先权尚未确认。

### 其他组件和验证问题

| 路线与问题 | 已有结果与取舍 |
|---|---|
| R03：已知辅助位无益的结果是否覆盖四层问题？ | P57 Acuaviva 等，[2026-08-04 预印本 v1，§2.2、命题 3.8](https://arxiv.org/html/2608.03825v1#S3.Thmtheorem8)给出一族由图构造的全连接矩阵，任意数量的零态或借用位都不降低其最少门数。该命题限定矩阵族，且计费单位是门。 |
| R05：少辅助位多控 X 有多少空间？ | [P19 v2 §§5.2–5.5](https://arxiv.org/html/2407.17966v2#S5.SS2)已有一、两根干净或借用位构造。P48 Dutta 等，[PRA 2025，预印本 v3 定理 2](https://arxiv.org/html/2502.01433v3#Thmtheorem2)显式限定 Construction 1。常见构造主张已覆盖；模板外最优性仍需独立下界。 |
| R05：Fredkin 的精确成本？ | P49 Yu、Ying，[2013 首稿 §5 定理 5.2，2015 发表时更名](https://arxiv.org/html/1301.3727v1#S5.Thmthm2)，三线、任意两比特门的最小数为五。P50 Cruz、Murta，[APL Quantum 2024，v3 图 1(f)、表 I](https://arxiv.org/pdf/2305.18128v3)给出全连接下七个 CNOT 加单比特门的构造。两种成本不能换算成彼此的最优性。 |
| R06：低重量输入能否完备检查？ | P51 Montanaro，[2012，v3 引言](https://arxiv.org/html/1105.3310v3#S1)已有多线性插值。对次数有界且无相位的输出差逐项应用即可。 |
| R05/R06：如何保证借用位相干归还？ | P52 Su 等，[ASPLOS 2026，v1 定理 6.2](https://arxiv.org/html/2508.17190v1#S6.Thmtheorem2)处理 X 和多控 NOT；P53 Li 等，[CAV 2026，v1 定理 4.1](https://arxiv.org/html/2608.13099v1#S4.Thmtheorem1)给出一般酉对易判据，[例 4](https://arxiv.org/html/2608.13099v1#Thmexample4)注入隐藏相位错误。保留作正确性检查的参照。 |

```mermaid
flowchart LR
  P59["P59 · 2007 · 双向构造"] -. "附录 A 比较" .-> P63["P63 · 2025 · 末段替换 · 预印本"]
  P61["P61 · 2020 · 多跳构造"] -->|"用作 W 模板"| P60["P60 · 2021 · 模板选择"]
  P61 -->|"补单向下界"| P38["P38 · 2023 · 全 D 最优 · RSI 报告"]
  P38 -.- P54["P54 · 2026 · 路径计价 · 预印本"]
  P38 -. "复杂性比较" .-> P57["P57 · 2026 · 全连接 · 预印本"]
  P40["P40 · 2024 · 全 Z 构造"] -. "表 I 比较" .-> P46["P46 · 2026 · 阶梯深度"]
  P41["P41 · 2025 · 单 Z/P 构造"] -. "表 I 比较" .-> P46
  P52["P52 · 2026 · 借用位判据"] -. "适用范围比较" .-> P53["P53 · 2026 · 酉判据"]
```

实线表示后文明确采用或扩展前作（P60 §IV-B 的 [13]、P38 §3 的 [NGM20]）。无箭头虚线仅表示主题相关，未核实继承关系；带箭头虚线表示后文明确比较前作（P63 附录 A 的 [64]、P46 表 I 和引文 [16]–[17]、P53 引言和引文 [27]、[P57 引言和引文 [19]](https://arxiv.org/html/2608.03825v1#S1.p5)）。P57 对照的是 P38 的复杂性归约。图只列这次核对的部分关系。

**覆盖限制。** 截止 2026-12-18，近期窗口从 2024-12-18 起，历史先例单独检索。aPaper arXiv、Scholar、DBLP 辅以原站、MIT、出版社、Crossref 和 OpenAlex。DBLP 报错、Scholar 部分查询无结果、Crossref 部分请求被限流。P43 的 HTML 在 §3.1 后截断，已转核 v1 PDF 文本；P38、P50、P60 也用 PDF 文本选段。未复现外部作者代码，未穷尽其他语言、引用链和等价数学表述。本次新增首稿中最近的是 P56（链上奇偶网络）；用于判断单向门数最优性的直接基线仍是 P38（全 D）。

## 历史文献编号

以下分组沿用[登记表](papers.json)的 `core_graph_scope` 和 `targeted_updates`，方便从旧笔记查回文献版本及[引用键](references.bib)。原综述见提交 `19764c3` 的 `apaper/landscape/report.md`。各组保留当时的检索日期，未随本次组件查新重新评估。

| 登记日期 | 用途 | 文献编号 |
|---|---|---|
| 2026-09-27 | 原综述核心图 | P01、P02、P03、P04、P05、P06、P07、P08、P09、P10、P11、P12、P13、P14、P15、P16、P17、P18、P19、P20 |
| 2026-11-11 | [选题路线评估](../synthesis/route-assessment-2026-11-11.md) | P21、P22、P23、P24、P25、P26、P27、P28 |
| 2026-11-23 | [临时数据清理](../synthesis/algebra-aware-cleanup-2026-11-23.md) | P29 |
| 2026-12-18 | [电路表示与验证范围](../synthesis/formal-verification-2026-12-18.md) | P30、P31、P32、P33、P34、P35 |
| 2026-12-18 | [首篇论文的研究范围](../synthesis/first-paper-scope-2026-12-18.md) | P36、P37 |
