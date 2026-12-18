# Q1 Grover oracle optimization: an evidence-linked research landscape

**Original core search and cutoff:** 2026-09-27. **Core recent window:** 2024-09-27–2026-09-27. **Core coverage:** preliminary; 20 papers, five overlapping routes. Later targeted updates follow.

## 2026-12-18：首篇论文的研究范围

[首篇选题决策](../synthesis/first-paper-scope-2026-12-18.md)已确定以组件为研究单位。下面分别核对“整体是否接近极限”和“组件是否少有人研究”。保留原核心图与截止日。

| 范围 | 定向核查 | 证据支持到哪里 |
|---|---|---|
| R01：黑盒查询与具体电路 | P36 Christof Zalka，[Grover's quantum searching algorithm is optimal](https://arxiv.org/html/quant-ph/9711070v2#S1)，1997 首稿，[Phys. Rev. A 1999](https://doi.org/10.1103/PhysRevA.60.2746)，v2 摘要和 §1；[P14 期刊摘要](https://cic.iacr.org/p/2/1/25) | P36 在单一标记项的黑盒模型下收紧 P18 的查询界。P14 的 78 个实现分属三种密钥长度。两者都不能给出固定宽度下完整迭代实现距最优深度的差距。 |
| R02：非线性组件 | [P05 摘要](https://eprint.iacr.org/2025/212)、[P06 摘要](https://eprint.iacr.org/2025/1494)与[既有选段记录](../papers/P06/reading.md)、[P22 v2 §§III–IV](https://arxiv.org/html/2503.06097v2) | 同一组件已有通用构造、专门构造和更小子组件的研究。P06 表 3、表 4 和附录 G 分别对应不同范围，不能直接外推改进幅度。 |
| R03：线性组件 | [P28 v2 §4.5 表 3 及脚注](https://arxiv.org/html/2511.18226v2#S4.T3)；P37 Namil Kim、Seungjun Baek、Wonwoo Song、Jongsung Kim，[Synthesizing Low-Depth Circuits of Linear Layers](https://eprint.iacr.org/2026/3296)，2026-12-13 发布，预印本摘要 | P28 在宽度 32 的同一组件上列出手工实现和算法 3 均为深度 10、105 个 CNOT；摘要所说多两个门对应算法 2。算法 3 针对特定手工子任务。P37 继续报告该组件的新结果，尚未独立核对。 |

近期窗口为 2024-12-18 至 2026-12-18，P36 另行追溯。aPaper 的 IACR 检索命中 P05、P06、P22，却漏掉原站可查的 P37；补查 IACR、arXiv 与 APS。这里用代表作判断研究范围，未统计论文密度、复现资源或建立同条件排名。

## 2026-12-18：电路表示与正确性验证

**已采纳的验证范围**：[形式化验证支撑核心创新](../synthesis/formal-verification-2026-12-18.md)。下列工具是可选的实现途径；项目只为支撑核心结论所需的关键推理安排 Lean 证明。

**建议（供讨论）**：沿用[工程选型](../code/README.md)。给组件声明输入、输出和辅助位条件；在当前固定线路的门集内，保存一份有序门列表，按需生成依赖图、Lean 项和仿真电路。
**依据**：[现有 Lean 定义](../theory/Q1Grover/Circuit.lean)已对同一门列表定义执行与计数。P32 给出了组合接口的先例，P30 展示了如何对小型中间表示证明性质。
**待核实**：导出时能否保留线序、门序和相位约定；共享来源本身无法证明导出器正确。
**复议条件**：引入中途测量或经典分支时，需明确可观察的经典结果及相应量子输出，重审当前的带符号基态语义（参见 P35）。

### 哪些做法常见，能保证什么？

| 问题 | 代表做法与依据 | 适用边界 |
|---|---|---|
| 如何表示电路？ | P33 §8.3 指出 Qiskit、OpenQASM 在测试和分析中广泛采用。[Qiskit 的编译流程](https://quantum.cloud.ibm.com/docs/en/api/qiskit/transpiler)从 `QuantumCircuit` 转成 `DAGCircuit`；P32 §II.1 用有类型的寄存器连接组件。 | 门列表用于重放，依赖图用于分析，OpenQASM 用于交换。流行程度不能决定某一表示是否满足证明需求。 |
| 如何发现错误？ | P34 §8.2.1 的 59 项量子软件测试实证研究中，48 项用过理想模拟器。小电路可直接检查复振幅。 | 这个比例描述测试后端；不能据此估算某个 SDK 的使用率。有限输入测试的结论限于所测样例。 |
| 两个实现是否等价？ | P31 和 [MQT QCEC 文档](https://mqt.readthedocs.io/projects/qcec/stable/equivalence_checking.html)介绍决策图、ZX 演算等方法。 | 先对齐输入子空间、输出线序和相位要求。该工具的 ZX 化简可能无结论；[测量分布等价](https://mqt.readthedocs.io/projects/qcec/stable/partial_equivalence.html)允许遗漏相对相位。 |
| 实现是否满足规格？ | P30 在证明器中定义电路语义；P35 讨论有经典变量和测量结果的程序逻辑。 | 定理覆盖所定义的语义和前提。两份电路即使等价，也可能共享同一个规格错误。 |

**四比特例子**：[AND 测试](../theory/Q1GroverTest/Circuit.lean)的两条辅助线以 `00` 开始并恢复为 `00`。数据位按 `00, 01, 10, 11` 排列时，期望的符号为 `+, +, +, −`。只比较计算基测量分布会漏掉最后的负号。对每个基态单独调用允许忽略全局相位的 [Statevector.equiv](https://quantum.cloud.ibm.com/docs/en/api/qiskit/qiskit.quantum_info.Statevector#equiv) 也会漏掉它。可用叠加输入检查相对相位；若要核对整个合法输入空间，应将四列振幅放在一起比较，并按规格同时检查辅助线。当前 Lean 定理固定了绝对符号；若另行允许全局相位，所有列也只能共用一个相位因子。

### 方法补充 R06

```mermaid
flowchart LR
  P30["P30 · 2021 · SQIR / VOQC · 证明先例"] -.- P35["P35 · 2026 · QEDIA · 预印本"]
  P31["P31 · 2022 · ZX 等价检查"] -.- P33["P33 · 2024 · 测试综述 · 预印本"]
  P33 -. "比较范围" .-> P34["P34 · 2026 · 测试实证综述"]
  P32["P32 · 2024 · Qualtran · 组件表示预印本"]
```

无箭头虚线为主题关联，未确认继承关系。带箭头虚线表示 P34 §11 明确比较了综述范围。P32 单列为表示方法。下表为这次定向核查的来源；原核心图范围不变。

| ID、作者与版本 | 核查位置与作用 |
|---|---|
| P30 Hietala 等，[A Verified Optimizer for Quantum Circuits](https://arxiv.org/html/1912.02250v3)，2019 首稿、2020 v3、POPL 2021 | §1 选段：SQIR 的酉语义与密度矩阵语义。 |
| P31 Peham、Burgholzer、Wille，[Equivalence Checking of Quantum Circuits With the ZX-Calculus](https://arxiv.org/abs/2208.12820v1)，IEEE JETCAS 2022 | 摘要：比较 ZX、路径和与决策图，指出其 ZX 方法涉及辅助位时的局限。 |
| P32 Harrigan 等，[Expressing and Analyzing Quantum Algorithms with Qualtran](https://arxiv.org/html/2409.04643v1#S2.SS1)，2024-09-06 预印本 | §II.1–2 选段：寄存器接口、计算图与调用图。 |
| P33 Paltenghi、Pradel，[A Survey on Testing and Analysis of Quantum Software](https://arxiv.org/html/2410.00650v1#S8.SS3)，2024-10-01 预印本 | §§4.3、5.1、8.3 选段：测试、证明与平台采用情况。 |
| P34 Li 等，[A Methodological Analysis of Empirical Studies in Quantum Software Testing](https://arxiv.org/html/2601.08367v2#S8.SS2.SSS1)，2026-04-13 v2、[TOSEM 2026](https://doi.org/10.1145/3819590) | §§8.2、11 选段：测试后端的样本统计与综述范围。 |
| P35 Ren 等，[QEDIA: Quantum Program Verification in Lean](https://arxiv.org/html/2610.17708v2#S4.SS2)，2026-10-13 首稿、12-06 v2 预印本 | §§3.2、4.2、4.4 选段：记录测量结果的执行路径与程序逻辑。 |

检索截止 2026-12-18，近期窗口 2024-12-18 至 2026-12-18，另追溯早期方法。aPaper 接口不可用，改查 arXiv、Crossref、OpenAlex 和官方文档。P35 是本表最近修订的预印本。本次没有运行外部验证器，也没有同条件的工具排名或全行业份额数据。

## 2026-11-23：R04 × R05 的第一个数学问题

[选题推导与判别实验](../synthesis/algebra-aware-cleanup-2026-11-23.md)：固定 AES 组件，考察两条数据链共享轮密钥时，能否从仍存活的线性组合便宜地清零或重建中间字，并在给定宽度下缩短完整迭代。P02 §3.2.2 已有按需 XOR 重建；P03 修正版 §6.1/Fig. 8 已有双分支基线。

新增方法先例 **P29 — The Role of Multiplicative Complexity in Compiling Low T-count Oracle Circuits**（Meuli 等，ICCAD 2019）。[原文](https://arxiv.org/html/1908.01609v1) §III–IV 已给出线性输入整理和原位 XOR 的 SAT pebbling；§V-C/Table II 与 §V-D/Fig. 6 分别是含 AES 的函数综合、8 位 S-box 的 pebbling 实验。前者不含双对比较与相位标记，后者不是全 AES 的精确调度。其方法应作近邻对照，不能把工具的组合本身报作创新。这是针对一个建模选择的定向核查，不改变原核心图或完整迭代最优仍未确定的判断。

## 2026-11-11：两条选题路线评估（定向更新）

**建议：以已有指标上的方法改进为主，以真实资源约束驱动的评价为辅。** 详见[完整分析与首轮实验门槛](../synthesis/route-assessment-2026-11-11.md)。本次检索截止 2026-11-11、近期窗口 2024-11-11–2026-11-11；新增 P21–P28，保留原 20 篇核心图的历史范围。

- **已有指标路线仍活跃且竞争强。** 除 P05/P06/P14/P15，新增核查 P21 CCQC、P22 Chen 等的复合域电路和 P28 循环矩阵线性层优化；优化目标已包括 TDW、FDW、密钥调度与清理。
- **新评价路线已有重要先例。** P23 SQUARE 的辅助比特存活体积、P24 Reqomp 的空间约束反计算、P25 的架构相关 active volume/reaction depth，以及 P26/P27 的后续清理研究，都限制了“首次提出”类主张。
- **攻击目标可能改变最优选择。** P03 corrected §3.5 Eq. (10) 已指出限时内部分区并行搜索关联单次迭代的 `D²W`；不限时单机成本则关联 `DW`。两者及其适用条件均不是新指标。
- **推荐待验证问题**：宽度和反馈延迟约束下，完整 oracle 的跨轮／密钥扩展／多明密文对清理调度。需证明方法区别与同口径收益；当前没有新颖性证明或资源复现。

### 新登记的竞争者与方法先例

| ID／论文／作者 | 版本与状态 | 本轮证据与作用 |
|---|---|---|
| **P21 — Constructing resource-efficient quantum circuits for AES**；Liao-Liang Jiang, Bin-Bin Cai, Fei Gao, Su-Juan Qin, Zheng-Ping Jin, Qiao-Yan Wen | Frontiers in Physics，2025-04-22；同行评审 | **全文选段**：§3–§5、Tables 8–9。CCQC 同时优化 TDW/FDW；Table 8 为 forward+adjoint，Table 9 为 forward-only。[原文](https://www.frontiersin.org/journals/physics/articles/10.3389/fphy.2025.1582819/full) |
| **P22 — Quantum circuit for implementing AES S-box with low costs**；Huinan Chen, Binbin Cai, Fei Gao, Song Lin | arXiv v1 2025-03-08、v2 2025-08-01；QIP 2026-02-11，同行评审 | **全文选段**：arXiv v2 §IV-B–D/Table XIV–XVII。102,800 是含量子密钥扩展的加密电路 T-depth×width；非完整 oracle。Table XVII 的“same T depth”文字与 100/80 行值不一致。[原文](https://arxiv.org/html/2503.06097v2)，[出版 DOI](https://doi.org/10.1007/s11128-026-05083-7) |
| **P23 — SQUARE: Strategic Quantum Ancilla Reuse for Modular Quantum Programs via Cost-Effective Uncomputation**；Yongshan Ding, Xin-Chuan Wu, Adam Holmes, Ash Wiseth, Diana Franklin, Margaret Martonosi, Frederic T. Chong | arXiv 2020-04-18、v2 2020-06-25；ISCA 2020，同行评审 | **全文选段**：§III-A–B。清理／复用、局部性、并行性和 active quantum volume 均有直接先例。[原文](https://arxiv.org/html/2004.08539v2) |
| **P24 — Reqomp: Space-constrained Uncomputation for Quantum Circuits**；Anouk Paradis, Benjamin Bichsel, Martin Vechev | arXiv 2022-12-20、v2 2024-02-09；Quantum 8, 1258，2024 | **摘要**：自动合成空间受限反计算与比特／门数折中；尚未检查代码或 AES 适配。[记录](https://arxiv.org/abs/2212.10395v2) |
| **P25 — Active volume: An architecture for efficient fault-tolerant quantum computers with limited non-local connections**；Daniel Litinski, Naomi Nickerson | arXiv v1 2022-11-28；按已核实记录列预印本 | **全文选段**：引言、§1。memory、active volume、reaction depth 与架构绑定；其 active volume 不等于 P23 的存活区间之和。[原文](https://arxiv.org/html/2211.15465v1) |
| **P26 — Parallel Spooky Pebbling Makes Regev Factoring More Practical**；Gregory D. Kahanamoku-Meyer, Seyoon Ragavan, Katherine Van Kirk | ePrint 2025-10-09、修订 2026-07-02；EUROCRYPT 2026，同行评审 | **摘要**：并行与测量辅助 pebbling 已被联合研究；实例是 Regev factoring，非 AES。[记录](https://eprint.iacr.org/2025/1887) |
| **P27 — Quantum Uncomputation of Clean and Dirty Ancilla Qubits**；Chenke Liu, Li Zhou, Boning Meng | arXiv 2026-08-10、v2 2026-10-11；预印本 | **摘要**：clean/dirty ancilla 统一形式化与 RwUn；新版摘要比较 Reqomp，不沿用搜索旧摘录中的百分比。[记录](https://arxiv.org/abs/2608.09578v2) |
| **P28 — Utilizing Circulant Structure to Optimize the Implementations of Linear Layers**；Buji Xu, Xiaoming Sun | arXiv 2025-11-23、v2 2026-05-24；ToSC 2026(2)，2026-06-11，同行评审 | **摘要及出版元数据**：AES MixColumn 自动合成深度 10；107/105 CNOT 仅见原文搜索摘录，未重建。[arXiv](https://arxiv.org/abs/2511.18226v2)，[期刊](https://tosc.iacr.org/index.php/ToSC/article/view/13012) |

对原路线的增补：R01 的成本模型对照加入 P25；R02/R04 的竞争者加入 P21/P22；R03 加入 P28；R05 的通用方法背景加入 P23/P24/P26/P27。旧核心图不因主题相似而增加未经证明的继承边；新增的可核查边保存在注册表。**近期新增工作**以 P26/P27 的 2026 修订及 P22/P28 的 2026 出版为代表；**最佳完整迭代**仍未确定。具体选题先复现 P03，再对照 P06/P14；自动清理方向需额外核对 P15/P24。

本轮 aPaper IACR、Scholar、arXiv 定向查询均零结果，使用原站、开放 HTML 与网页检索补证。P14/P15 PDF 下载返回 403，NIST PDF 获取失败；ToSC 直取受访问挑战限制。P15 的既有全文选段证据保留，本轮未重审。详细查询与覆盖缺口见[评估 §7](../synthesis/route-assessment-2026-11-11.md#7-检索与证据边界)和注册表 `targeted_updates`。无代码运行或数值复现。

## 2026-11-04：下一阶段阅读建议（定向复核）

**建议下一篇读 P06：Quantum Circuit Synthesis for AES with Low DW-cost，使用 2025-11-27 修订版；随后对照 P14：Quantum Analysis of AES 的 2025 版本。** 这是从理解 P03 的实现转向研究低资源电路的阅读建议，不是完整 Grover 攻击的全球最优排名。

- **P06 主攻低宽度与深度×宽度折中。** 原位 S-box、中间态用于清除输入、有限域乘法并行化、密钥扩展与轮函数协同优化构成清晰的技术链。适合识别“改进来自哪个模块、靠什么资源交换”。关键证据沿用本报告 §4 的 Table 4/footnote 3/Appendix G 审查；其比较电路遗漏需要在统一基准时补齐，补齐本身不等于新算法贡献。
- **P14 是低深度与架构侧的重要对手。** 官方摘要给出 78 种 AES 实现、P03 估计器问题的分析及 MAXDEPTH 下的成本；适合防止仅击败旧基线。摘要中的最优表述不能自动延伸到其后所有工作。
- **P05 与 P15 按选题补读。** 若选择非线性组件，核对 P05 的最小 T-depth/width 的适用条件；若选择清理与辅助比特复用，核对 P15 的 oracle 转换，避免重复已有方法。

建议的研究目标是：在相同密钥长度、明密文对数、成功概率、门模型与测量假设下，使完整 oracle 或完整 Grover 迭代在一个明确指标上优于现有强基线，并报告其他指标的代价。目前尚未确认这一口径下的统一最优论文。

本次检索日为 **2026-11-04**。aPaper 的 IACR 查询 `AES quantum`（2025–2026）及 Scholar 查询 `AES quantum circuit Grover low depth width`（2025–2026）均返回零结果；已知论文仍能从原站取得，因此不能据此推断无更新。补充网页检索与 [P06 原站](https://eprint.iacr.org/2025/1494)、[P14 期刊页](https://cic.iacr.org/p/2/1/25)复核支持上述选择，但没有完成全领域更新。另检出 [Constructing resource-efficient quantum circuits for AES](https://www.frontiersin.org/journals/physics/articles/10.3389/fphy.2025.1582819/full)（2025，CCQC 方法），作为待核对候选：本次只检查搜索摘录，尚未统一其完整 oracle 成本。原有核心图的 2026-09-27 覆盖日期保留；本次未新增资源复现或全文审查。

2026-11-11：已开始 [P06 逐篇阅读](../papers/P06/reading.md)，引用键沿用 `LiaoLuo2025DW`。针对读者的“最大创新”问题，补查 §1.2、§3.1 Theorems 1–2、§3.2 开头与 Table 3：核心方法可概括为利用复合域求逆中间值清除输入的直接原位 S-box 构造。此为选段解释，不新增全局最优或谱系判断，原检索截止日期不变。

## 1. Core evolution graph

Nodes retain the project's G01–G09 aliases as P01–P09; IDs do not encode chronology. Placement uses one primary route per node; the JSON records cross-membership. Labels give initial/publication years where they differ, plus important revisions.

**Legend:** solid `uses`/`extends` edges have documentary evidence; dashed `comparison` edges mean the later paper compares with the earlier one, not that superiority is independently established. Dashed **“thematic relation, not verified lineage”** edges are analyst links. Yellow dashed-outline nodes are preprints; blue nodes are reproduction/portability baselines. “Candidate” indicates an unresolved assessment, not a verified optimum. The P04→P14 comparison belongs to P14's **2025 revision**, not its initial 2022 release.

```mermaid
flowchart TB
  subgraph R01["R01 - Search and complete-oracle accounting"]
    P01["P01 Grover search | 1996 | foundation"]
    P18["P18 Tight search bounds | 1996 / 1998 | foundation"]
    P02["P02 AES resource estimates | 2015 / 2016 | foundation"]
    P03["P03 Full AES and LowMC oracles | 2019 / 2020; corrected 2023 | baseline"]
    P08["P08 DES and 3DES | 2024 | portability baseline"]
    P20["P20 Qarton | 2026 | PREPRINT; tool candidate"]
  end
  subgraph R02["R02 - Nonlinear synthesis"]
    P10["P10 Reduced-cost AES | 2019 / 2020 | milestone"]
    P11["P11 Fewer-qubit AES | 2020 | milestone"]
    P12["P12 Lower T-depth AES | 2022 | milestone"]
    P05["P05 Minimal-depth or width | 2025 | frontier candidate"]
    P09["P09 SMT encoding | 2026 | PREPRINT; component candidate"]
  end
  subgraph R03["R03 - Linear synthesis and scheduling"]
    P17["P17 Linear reversible depth | 2021 | route foundation"]
    P04["P04 Low-depth linear layer | 2024 | milestone"]
    P16["P16 Linear-layer framework | 2025 | PREPRINT; candidate"]
  end
  subgraph R04["R04 - Round and key-schedule co-design"]
    P13["P13 Mixing-XOR and shared pipeline | 2023 | milestone"]
    P14["P14 Quantum Analysis of AES | 2022 preprint / 2025 revision | candidate"]
    P06["P06 Low DW-cost AES | 2025 | frontier candidate"]
  end
  subgraph R05["R05 - Cleanup, comparison and diffusion"]
    P07["P07 Temporary logical-AND | 2017 / 2018 | foundation"]
    P19["P19 Conditionally clean ancillae | 2024 / 2025 | component candidate"]
    P15["P15 FFQC-to-oracle transformation | 2026 | frontier candidate"]
  end
  P01 -->|"uses"| P02
  P18 -->|"uses"| P03
  P02 -->|"uses"| P03
  P02 -.->|"comparison"| P10
  P10 -.->|"comparison"| P03
  P03 -.->|"comparison"| P12
  P11 -.->|"comparison"| P12
  P12 -->|"extends"| P13
  P12 -.->|"comparison"| P05
  P05 -.->|"comparison - Keccak only"| P09
  P17 -->|"extends"| P04
  P04 -.->|"thematic relation, not verified lineage"| P16
  P03 -->|"extends - architecture"| P14
  P04 -.->|"comparison - 2025 revision"| P14
  P14 -.->|"comparison"| P06
  P07 -->|"uses"| P19
  P11 -->|"uses"| P15
  P14 -->|"uses - AES components and schedule"| P15
  P03 -.->|"thematic relation, not verified lineage"| P08
  P03 -.->|"thematic relation, not verified lineage"| P20
  classDef preprint fill:#fff3cd,stroke:#856404,stroke-dasharray:5 3;
  classDef baseline fill:#dceeff,stroke:#24527a;
  class P09,P16,P20 preprint;
  class P03,P08 baseline;
```

## 2. Route comparison

### Accounting contract

For fixed classical pairs, use the predicate and clean-workspace contract from the [research plan](../../docs/research-plan.md):

```text
f(K) = AND_i [E_K(P_i) = C_i]
O_f |K>|0_workspace> = (-1)^f(K) |K>|0_workspace>
Grover iteration = phase oracle followed by key-register diffusion
```

Report four separate objects: **encryption; complete phase oracle; complete iteration; successful key-recovery attack**. A fixed-key encryption oracle is not a coherent candidate-key implementation.

| Contract item | Required normalization |
|---|---|
| Search problem | Key/block size, number of pairs, marked-key count assumptions, target success, verification and retries |
| Circuit interface | In-place/out-of-place, preserved registers, clean/dirty/conditionally clean ancillas, all required final states |
| Gate model | NCT and Clifford+T separately; specify decomposition, measurements, feed-forward and topology |
| Resources | Peak live width, full scheduled depth, T-depth, family counts and measurements from the same circuit/schedule |
| Products | Label full-depth×width, T-depth×width and author-defined Toffoli-depth×width separately |
| Parallelism | Number of processors, partition policy, aggregate work and per-processor depth cap |

For a strictly unitary compute–mark–uncompute construction, gate counts can be written as `2 C_compute + C_mark`; the diffuser is additional. Measurement-assisted cleanup requires its own count and schedule. Width is peak liveness, not the sum of independently optimized component widths; full depth cannot be inferred from T-depth alone.

For known `M`, ideal Grover success is `sin²((2j+1) asin(sqrt(M/2^k)))` after `j` iterations (P01, P18). The familiar square-root count has assumptions. Under the ideal-cipher/independent-pair approximation, expected false matches are approximately `(2^k−1) 2^(−nr)`. Thus AES-128 with one pair has roughly one additional matching key in expectation; two pairs reduce that expectation to roughly `2^−128`. This guides the baseline's pair count but does not prove uniqueness for a concrete transcript. Finding a matching key and recovering the original key are different success events.

### Comparison table

| Route and question | Foundations and turning points | Methods and strengths | Conditions and limitations | Recent work and conditional assessment | Read/reproduce first |
|---|---|---|---|---|---|
| **R01 Search/accounting:** how does a circuit become a successful, reproducibly costed search? | P01/P18 search; P02 early explicit AES costing; P03 executable predicates and corrected estimates | Transcript matching, success analysis, depth-limited parallel search; connects local circuits to attack cost | Match pair count, marked keys, success and processor assumptions; include diffusion and final verification | P14 revisits architectures/estimator issues; P20 offers large-circuit tooling. Complete-iteration leader **undetermined** | Corrected P03; P08 later for cross-cipher portability |
| **R02 Nonlinear synthesis:** which S-box is best after integration? | P02/P10 early cost reductions; P11 width; P12 T-depth/width; P13 shared pipeline | Algebraic synthesis, in-place designs, small exact synthesis; exploits nonlinear bottlenecks | Match input/output contract, ancillas and gate model; local optimality does not imply an optimal attack | P05 low-T-depth/minimal-width variants; P06 in-place S-boxes; P09 bounded NCT synthesis. **Candidates in different domains** | P12's tradeoff spectrum, then P05/P06 |
| **R03 Linear synthesis/scheduling:** how much full depth remains in linear layers? | P17 depth-oriented greedy/divide-and-conquer methods; P04 applies improved greedy synthesis to AES; P13 integrates linear/nonlinear scheduling | CNOT synthesis and gate reordering; can improve full depth even when T-count is unchanged | Match binary map, topology, ancillas, permutation treatment and scheduler; reported depth can depend on software order | P04 claims ancilla-free MixColumns depth 10; P16 explores reordering; P09 supplies small exact-synthesis examples. **No verified minimum** | P17, then P04 with a fixed scheduler |
| **R04 Round/key co-design:** which schedule best trades live workspace for depth? | P02/P10; P03; P11 zig-zag; P12 in-place rounds; P13 shared forward/adjoint pipeline | Round overlap, key-schedule overlap, lifetime reuse and compressed pipelines; addresses whole-cipher dependencies | Candidate keys must remain coherent; fixed-key preprocessing is not interchangeable; mark/cleanup boundary affects reuse | P04/P14 architectures; P06 narrow candidate; P15 redistribution using P14 components. **Pareto candidates**, not one winner | P03 baseline, P13 architectural prior art, then P14/P06 |
| **R05 Cleanup/comparison/diffusion:** how can workspace be restored more cheaply? | P07 temporary logical-AND; P03 complete predicate | Measurement-assisted erasure, global vs local cleanup, clean/dirty/conditionally clean multi-control constructions | Verify phase behavior, borrowed-state restoration, feed-forward and measurement latency; distinguish equality from arithmetic comparison | P19 few-ancilla multi-control methods; P06 final-round cleanup omission; P15 unitary oracle transformation. **Integration leader undetermined** | P07 and P03 before P19/P15 substitutions |

“Foundation” denotes an anchor for this scoped route, not necessarily the first paper in the broader topic. In particular, P07 credits earlier AND/decomposition work, and P17 is not the origin of all linear reversible synthesis. Generic reversible-computation and pebbling history remains an expansion area.

## 3. Core paper cards

Dates below distinguish first repository release from formal publication; a repository deposit need not be the earliest circulation. Exact unknown release dates remain unknown. Original titles and full author lists are retained here and in the JSON.

### Foundations and the reproducible baseline

**P01 / G01 — A fast quantum mechanical algorithm for database search.** Lov K. Grover. STOC **1996**; arXiv v1 1996-05-29, checked v3 1996-11-19; earliest exact public day not established. **Read: selected full text (2026-09-28).** Inspected STOC §§1–4, pp. 212–215, and arXiv v3 §§1–3 plus §4 p. 4; detailed convergence proofs not audited. The search foundation supplies the query-level speedup; it does not specify AES predicate cost. The v3 §3 closing paragraph explicitly requires phase marking to leave no state trace, enabling interference. [Primary record and DOI](https://arxiv.org/abs/quant-ph/9605043); [version-specific sources and reading progress](../papers/P01/reading.md).

**P18 — Tight bounds on quantum searching.** Michel Boyer, Gilles Brassard, Peter Høyer, Alain Tapp. Preprint **1996-05-23**; *Fortschritte der Physik* **1998**. **Read: abstract.** Essential for exact success probability, multiple solutions and unknown solution count. Its arXiv upload precedes P01's upload but discusses Grover's already circulating algorithm; upload order is not an invention-priority claim. [Primary record](https://arxiv.org/abs/quant-ph/9605034); evidence: Abstract and journal reference.

**P02 / G02 — Applying Grover's algorithm to AES: quantum resource estimates.** Markus Grassl, Brandon Langenberg, Martin Roetteler, Rainer Steinwandt. Preprint **2015-12-15**; PQCrypto **2016**. **Read: selected full text** (reading update 2026-09-28, arXiv v1): §1–2, §3.1, selected §3.2 passages, §3.3–3.4/Figure 3/Tables 2–5, and §4; component constructions not audited. Early explicit Clifford+T estimates for all three AES key sizes establish the cipher-to-search resource question. §3.4 explicitly includes AES computation and reversal; numerical inconsistencies remain open in the [reading record](../papers/P02/reading.md). [Primary record](https://arxiv.org/abs/1512.04965); historical attribution cross-checked in P03 and P15 Appendix B.

**P03 / G03 — Implementing Grover oracles for quantum key search on AES and LowMC.** Samuel Jaques, Michael Naehrig, Martin Roetteler, Fernando Virdia. Initial ePrint **2019-10-03**; EUROCRYPT **2020**; **corrected 2023-06-07**. **Read: selected full text**, particularly §3.3, §6 and Table 9. Milestone and recommended baseline: executable predicates, pair-dependent resources and explicit estimator corrections. AES estimates were corrected; LowMC was not revised. §6.2 omits diffusion in attack estimates. [Paper](https://eprint.iacr.org/2019/1146), [artifact](https://github.com/microsoft/grover-blocks). Artifact metadata inspected; no reproduction.

Reading session started **2026-09-28**: [reader-led record and source coverage](../papers/P03/reading.md). Primary metadata and abstract rechecked; prior full-text evidence and field-level assessments retained.

**2026-11-02, reading evidence update:** §§4.1, 4.3 and 4.5–4.6 clarify that P03 combines an adapted BP12 S-box/AND implementation, in-place key expansion, delayed round cleanup, and a choice between inherited PLU MixColumn and Maximov's wider, shallower design. In-place MixColumn itself is explicitly credited to GLRS16, not introduced here. Tables 1–2 were visually checked in the corrected PDF; see [Q16 and detailed coverage](../papers/P03/reading.md). This single-paper check does not refresh the landscape search, rankings or lineage graph; no circuit resources were reproduced.

### Nonlinear synthesis and architectural turning points

**P10 — Reducing the Cost of Implementing AES as a Quantum Circuit.** Brandon Langenberg, Hai Pham, Rainer Steinwandt. ePrint **2019-07-23**; later IEEE TQE **2020** publication uses the expanded title “Reducing the Cost of Implementing the Advanced Encryption Standard as a Quantum Circuit.” **Read: abstract.** Early joint S-box/key-expansion reduction; P03 §4.1 explicitly ports and compares its S-box. [Preprint](https://eprint.iacr.org/2019/854); publication identity corroborated by [P14's bibliography](https://cic.iacr.org/p/2/1/25). Bibliography here consistently cites the preprint identity.

**P11 — Quantum Circuit Implementations of AES with Fewer Qubits.** Jian Zou, Zihao Wei, Siwei Sun, Ximeng Liu, Wenling Wu. ASIACRYPT **2020**; exact first release unknown. **Read: abstract.** Width-focused turning point using inverse-S-box and key-schedule changes; P15 Appendix B explicitly reuses its improved zig-zag architecture. [CryptoDB record](https://www.iacr.org/cryptodb/data/paper.php?pubkey=30716); evidence: Abstract and P15 Appendix B. Encryption-side widths are not complete-oracle widths.

**P12 — Synthesizing Quantum Circuits of AES with Lower T-depth and Less Qubits.** Zhenyu Huang, Siwei Sun. First ePrint **2022-05-23**, revised **2022-09-14**; ASIACRYPT **2022**. **Read: abstract.** In-place round construction and a spectrum of width/T-depth choices; a useful baseline for component tradeoffs and an explicit starting point for P13. [Primary record](https://eprint.iacr.org/2022/620); evidence: Abstract. Its comparisons with EUROCRYPT 2020 precede P03's 2023 correction. The precise domain of its minimality claim remains to audit.

**P13 — Improved Quantum Circuits for AES: Reducing the Depth and the Number of Qubits.** Qun Liu, Bart Preneel, Zheng Zhao, Meiqin Wang. ePrint approved **2023-09-24**; ASIACRYPT **2023**. **Read: abstract.** Mixing-XOR and a share technique combine an S-box and its adjoint in a pipeline, explicitly extending P12. This is important prior art for joint scheduling and ancilla reuse. [Primary record](https://eprint.iacr.org/2023/1417); evidence: Abstract; [publication record](https://www.iacr.org/cryptodb/data/paper.php?pubkey=33484).

**P05 / G05 — Constructing Quantum Implementations with the Minimal T-depth or Minimal Width and Their Applications.** Zhenyu Huang, Fuxin Zhang, Dongdai Lin. First ePrint **2025-02-12**, major revision **2025-03-04**; EUROCRYPT **2025**. **Read: abstract.** Recent nonlinear candidate: compact T-depth-3 AES S-boxes and separate narrow constructions. These are different objectives/variants; neither establishes a complete-oracle optimum. [Primary record](https://eprint.iacr.org/2025/212); evidence: Abstract and publication label. Theorem domains and cleanup contracts need full-text verification.

**P06 / G06 — Quantum Circuit Synthesis for AES with Low DW-cost.** Haoyu Liao, Qingbin Luo. First ePrint **2025-08-19**, revised **2025-11-27**; ASIACRYPT **2025**. **Read: selected full text**, Table 4, footnote 3 and Appendices F–H. Combines in-place S-boxes, specialized nonlinear components and key scheduling. A strong low-width candidate, but its reported oracle omits comparison and uses measurement-assisted decomposition. [Paper](https://eprint.iacr.org/2025/1494), [S-box artifact](https://github.com/lhyGovinda/AES-with-In-Place-S-Boxes). Artifact README inspected, not run; it describes two S-box implementations rather than a reproduced full search.

**P09 / G09 — Novel SMT Encoding for Quantum Circuit Optimization.** Youbo Guo, Fengrong Zhang, Lei Liao, Yongzhuang Wei, Baocang Wang, Xiaogang Zhou. Approved **2026-08-28**; **preprint**. **Read: abstract.** Recent exact-G/at-most-G encoding candidate with bounded no-ancilla NCT claims for a Keccak S-box and a small linear-layer example. The comparison to P05 is not an AES improvement claim. [Primary record](https://eprint.iacr.org/2026/1815); evidence: Abstract/History. Solver witnesses, lower bounds and acceptance status remain unverified.

### Linear layers and integrated architectures

**P17 — Reducing the Depth of Linear Reversible Quantum Circuits.** Timothée Goubault de Brugière, Marc Baboulin, Benoît Valiron, Simon Martiel, Cyril Allouche. IEEE TQE **2021**; later arXiv deposit **2022-01-17**; earliest exact release unknown. **Read: abstract.** Route foundation for depth-oriented divide-and-conquer and greedy linear synthesis, explicitly identified as a starting point by P04. [Primary record](https://arxiv.org/abs/2201.06380); evidence: Abstract and journal reference. The 2022 upload is not a distinct follow-up paper.

**P04 / G04 — Quantum Circuits of AES with a Low-depth Linear Layer and a New Structure.** Haotian Shi, Xiutao Feng. First ePrint **2024-03-01**, revised **2024-10-06**; ASIACRYPT **2024**. **Read: abstract.** Extends depth-oriented greedy synthesis and introduces a compressed pipeline. Authors report ancilla-free MixColumns depth 10. [Primary record](https://eprint.iacr.org/2024/381); evidence: Abstract/History. Its separate encryption-oracle result for Simon must not be substituted for this Q1 candidate-key predicate. Conference year 2024 is retained despite a proceedings copyright-year difference.

**P14 — Quantum Analysis of AES.** Kyungbae Jang, Anubhab Baksi, Hyunji Kim, Gyeongju Song, Hwajeong Seo, Anupam Chattopadhyay. Initial ePrint **2022-05-31**; checked revision **2025-06-22**; CIC **2025**, volume 2, issue 1. **Read: abstract and publication metadata/references.** Essential architectural competitor: the authors describe 78 implementations, estimator corrections and depth-limited search analysis. [Publication](https://cic.iacr.org/p/2/1/25), [ePrint](https://eprint.iacr.org/2022/683), DOI `10.62056/ay11zo-3y`. Comparisons against 2024 work belong to the later revision; June 22 is the ePrint revision date, not an asserted publication day. Full numerical reconciliation with corrected P03 is pending.

**P16 — A Framework for Efficient Quantum Implementations of Linear Layers.** Kyungbae Jang, Anubhab Baksi, Hwajeong Seo. Approved **2025-10-17**; **preprint**. **Read: abstract.** Recent linear-scheduling candidate: gate reordering affects reported depth for AES MixColumn, S-box internals and finite-field operations. [Primary record](https://eprint.iacr.org/2025/1915); evidence: Abstract/History. This motivates separating algebraic circuit quality from scheduler artifacts; no direct lineage from P04 or numerical superiority is established here.

### Cleanup and broader accounting

**P07 / G07 — Halving the cost of quantum addition.** Craig Gidney. First preprint **2017-09-19**; checked arXiv v3 **2018-06-13**; *Quantum* **2018**, article 74. **Read: full-text HTML**, especially Figures 3 and 5. Reusable four-T temporary logical-AND with zero-T measurement-assisted erasure; zero T does not mean zero measurement/Clifford/latency cost. The paper discusses Grover use, intermediate phase-sensitivity restrictions and ancilla growth, and credits earlier work. [Full text](https://arxiv.org/html/1709.06648v3); [DOI](https://doi.org/10.22331/q-2018-06-18-74).

**P19 — Rise of conditionally clean ancillae for efficient quantum circuit constructions.** Tanuj Khattar, Craig Gidney. First preprint **2024-07-25**, checked v2 **2025-05-20**; *Quantum* **2025**, article 1752, published May 21. **Read: selected full text**, §1–5.2/Table 1 plus comparator-heading check. Recent multi-control candidate relevant to equality/marking and diffusion. [Full text](https://arxiv.org/html/2407.17966v2); evidence: §3, §5.2 Figure 3. Borrowed states require restoration; the clean-ancilla construction explicitly uses P07 measurement-based cleanup. §6.3's arithmetic comparator is `LessThanConst`, not AES equality.

**P15 — Low-Depth Construction of Grover Oracles from Fully Functional Quantum Circuits.** Behzad Abdolmaleki, Jiaqi Gu. Full-version ePrint approved **2026-03-22**; IEEE QCNC **2026**, as labeled by the official ePrint record. **Read: selected full text**, §1.1, §3.2, §4 and Appendix B. Direct prior art for removing local cleanup and reintroducing depth-preserving cleanup within a computational-basis/unitary-reversal framework. [Paper](https://eprint.iacr.org/2026/568). Appendix B uses P11 and P14, but its AES width numbers explicitly omit comparison and marking. Schedule dependence, width tradeoffs and an arithmetic typo require care; see §4 below.

**P08 / G08 — A Quantum Circuit to Execute a Key-Recovery Attack Against the DES and 3DES Block Ciphers.** Simone Perriello, Alessandro Barenghi, Gerardo Pelosi. IEEE QCE **2024**, September 15–20; exact first public release unknown. **Read: metadata and artifact README.** Portability baseline, not an AES competitor: the author artifact describes S-box tests and attack-metric generation in NCT+H and Clifford+T. [Artifact](https://github.com/paper-codes/2024-QCE), [DOI](https://doi.org/10.1109/QCE60285.2024.00011). Its QRAM-free Grover and QRAM-using 3DES meet-in-the-middle settings must remain separate. No experiments run.

**P20 — Building Quantum Circuits with Qarton.** André Schrottenloher. Received **2026-09-23**, approved **2026-09-26**; **preprint**. **Read: abstract.** Newest verified core release, introducing hierarchical logical-circuit representation and resource estimation for large cryptanalytic computations. [Primary record](https://eprint.iacr.org/2026/2191); evidence: Abstract/History. Tool candidate only: no code inspected or AES resource result verified.

## 4. Newest work versus best-supported choices

### Newest verified core releases and recent revisions

| Date | Work | What is recent | Status / evidence |
|---|---|---|---|
| 2026-09-26 | P20 Qarton | New resource-estimation tool paper | Preprint; abstract |
| 2026-08-28 | P09 SMT encoding | New bounded-synthesis paper | Preprint; abstract |
| 2026-03-22 | P15 FFQC transformation | Full-version ePrint | QCNC label verified; selected full text |
| 2025-11-27 | P06 low DW-cost | Revised Clifford+T oracle/encryption appendices | ASIACRYPT 2025; selected full text |
| 2025-10-17 | P16 linear framework | New reordering paper | Preprint; abstract |
| 2025-06-22 | P14 Quantum Analysis of AES | Revised work first posted in 2022 | CIC 2025; abstract |

P04's 2024 revision/publication, P05's 2025 publication and P19's 2025 revision/publication also fall inside the recent window. “Newest” here means within the verified core set, not an exhaustive claim about every paper available at cutoff.

### Numerical evidence: three different accounting boundaries

These are **transcribed author results, not reproduced benchmarks**. The separate tables are intentional: their metrics and circuit boundaries do not support a cross-paper ranking.

**A. Reproduction target — P03, corrected Table 9, lower AES-128 `r=2`, IP row.** This row is in the block minimizing the paper's `G_D² G_W` objective; IP denotes in-place MixColumn. Comparison is included; the diffuser is additional.

| Full logical depth | Peak logical qubits | T-depth | T gates | CNOT | 1-qubit Clifford | Measurements |
|---:|---:|---:|---:|---:|---:|---:|
| 3,416 | 8,743 | 128 | 109,820 | 571,006 | 182,255 | 27,455 |

Source: [corrected P03](https://eprint.iacr.org/2019/1146.pdf), §3.3 and Table 9; §6.2 explains the omitted diffuser in attack costing. Do not use original 2020 counts as though they were corrected results.

**B. Low-width completion candidate — P06, Appendix G/Table 10, 2025-11-27 revision.** AES-128 encryption/uncomputation portion of the single-pair predicate, **excluding ciphertext comparison**, with measurement-assisted mappings and no diffuser.

| T-depth | Peak logical qubits | T-depth×width | T gates | CNOT | 1-qubit Clifford | Measurements |
|---:|---:|---:|---:|---:|---:|---:|
| 232 | 724 | 167,968 qubit-T-layers | 77,792 | 343,424 | 137,768 | 19,448 |

Source: [P06](https://eprint.iacr.org/2025/1494.pdf), Appendix G opening paragraph and Tables 7–10. This is the lowest T-depth×width point **within Table 10 as presented by the authors**; the preceding rows and their original contracts were not independently reconstructed. It cannot be ranked against A's `r=2`, comparison-inclusive, full-depth objective.

Three distinctions matter:

- **Table 4:** `120 × 544 = 65,280` uses the authors' “Toffoli depth” convention. Footnote **3** explicitly excludes layers replaceable by `QAND†`. It is neither full logical depth nor strictly unitary NCT depth, and it is an encryption-side figure.
- **Appendix G:** forward/reverse resource calculation exploits measurement-assisted QAND cleanup and omitted final-round local uncomputation. Measurements and classical dependencies must enter any full-depth estimator; mechanically doubling a unitary circuit count is insufficient.
- **Appendix H/Table 11:** fixed-key encryption permits classically precomputed key expansion. Its resources cannot replace coherent candidate-key scheduling in Q1 key search.

**C. Conditional shared-component width claim — P15 Appendix B, referring to P14.** These are forward target-function `F` resources, not a completed phase oracle.

| Variant | Logical qubits | Boundary and provenance |
|---|---:|---|
| P14 architecture as quoted by P15 | 7,280 | Baseline not independently checked in P14's original table |
| P15 modified ancilla redistribution | 7,104 | Same named AES components/key schedule; comparison and marking excluded |

Source: [P15](https://eprint.iacr.org/2026/568.pdf), Appendix B, Step 2 and final paragraphs. This supports an **author-reported, conditional component-width reduction**, not a complete-oracle record. Appendix B also contains `2 × 62 = 114`, an unresolved arithmetic typo, and depth-647 terminology that needs reconciliation with P14. Neither is silently corrected into a verified saving here. P15's unitary/global-reversal discussion should not be combined automatically with measurement-assisted P06/P19 costs.

### What can be recommended now?

- **Best first reproduction target:** P03's corrected AES implementation, because its predicate boundary, estimator fixes and artifact are explicit.
- **Low-width/low-T-depth-width AES candidate:** P06, after adding matched pair handling, comparison, cleanup and diffusion.
- **Low-depth and architecture-space competitor:** P14, pending full-text normalization against corrected P03.
- **Nonlinear frontier:** P05/P06, with distinct width/T-depth contracts; P09 for bounded small-component synthesis, not an AES record.
- **Linear frontier:** P04/P16, pending common scheduler and circuit verification.
- **Oracle-aware cleanup and multi-control frontier:** P15/P19, under their different unitary/measurement and ancilla assumptions.

No paper is designated a universal complete-iteration winner, and no independently checked theorem of global AES optimality is asserted.

### Competitors retained on the watchlist

| Candidate | Why it could change the assessment | Why not promoted to the core ranking |
|---|---|---|
| **P22**, Chen, Cai, Gao, Lin, *Quantum circuit for implementing AES S-box with low costs*; [ePrint 2025/454](https://eprint.iacr.org/2025/454), [arXiv 2503.06097](https://arxiv.org/abs/2503.06097), QIP 2026 [DOI](https://doi.org/10.1007/s11128-026-05083-7) | AES S-box and reported T-depth×width 102,800 could affect the low-cost frontier | **2026-11-11 更新**：v2 §IV/Table XIV 确认为含量子密钥扩展的加密电路；完整 oracle 未统一。不能与 P06 的 167,968 直接排名；详见报告开头及选题评估 |
| [ePrint 2025/1664](https://eprint.iacr.org/2025/1664), large-S-box MILP candidate | Optimization of nonlinear components | Retrieved description uses U+CX-transpiled depth; not normalized to Clifford+T/full-oracle accounting |
| [ePrint 2026/1446](https://eprint.iacr.org/2026/1446), LLM-assisted circuit optimization, revised 2026-08-06 | Recent implementation/search methodology | Preprint, chiefly lightweight-cipher evidence; AES complete-oracle claim and independent verification not established |
| ADOQ and newer multi-controlled-gate decompositions | Could affect comparison/diffusion or implementation automation | Candidate identities, versions and compatible cost models require a dedicated expansion round |
