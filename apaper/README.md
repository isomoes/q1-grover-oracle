# Q1 Grover Oracle Research Workspace

Keep the field map, paper reading records, synthesis, models, experiment code, and results together in `apaper/`. Each project covers one research direction, so there is no topic subdirectory.

## Landscape

- [Evolution graph, route comparisons, and reading recommendations](landscape/report.md)
- [Paper identities, versions, and evidence](landscape/papers.json)
- [Verified bibliography](landscape/references.bib)

The map contains 20 core papers and five routes, searched on 2026-09-27 with preliminary coverage. Its evidence-reading levels describe source inspection, not the user's understanding.

2026-12-18：[电路表示与正确性验证](landscape/report.md#2026-12-18电路表示与正确性验证)：建议用带寄存器接口的组件描述电路，从同一份门序列派生依赖图，分别记录仿真、等价检查和证明的结论。P30–P35 为方法补充，保留原工程选型。

2026-11-23：[从理论到代码的首选切口](synthesis/algebra-aware-cleanup-2026-11-23.md)：用二元线性关系决定哪些轮密钥中间字可清理，在两条数据链共享轮密钥时比较调度。新增 P29 作为方法先例；例中的两层 CNOT 是局部门推导，非 AES 端到端结果。

2026-11-11：完成[两条选题路线的定向评估](synthesis/route-assessment-2026-11-11.md)，新增 P21–P28 八篇竞争者／方法先例；原 20 篇核心图保留历史覆盖。建议以已有指标上的完整 oracle 方法改进为主，以宽度和测量反馈约束下的评价为辅；尚无本地资源复现或已证新颖性。

2026-11-04：已在[报告开头](landscape/report.md)补充下一阶段阅读建议：先 P06（低 DW-cost，2025-11-27 修订版），随后对照 P14（2025 版本）。此次为定向复核，完整 Grover 迭代的统一最优仍未确定。

## Paper reading

Interactive reading records cover P01/G01, P02/G02, P03/G03, and P06/G06. P03 remains the recommended reproduction baseline for the later complete-oracle study. Preserve P01–P20 and the G-series aliases already recorded in the map.

Create `papers/<paper-id>/` when reading begins. Keep paper identity, versions, routes, key evidence, and the reading-record link in the shared [paper registry](landscape/papers.json). Each paper's `reading.md` briefly records what it does, questions actually raised or adopted by the reader, selected-note links, and source inspection coverage. Create `notes.md` when the reader selects something for retention. The reader chooses the direction; a paper ID alone does not start a lesson or an assistant-generated question list. Keep original papers and supporting materials together in the shared [sources folder](sources/), using distinct filenames for different versions. Check existing identifiers, versions, and SHA256 checksums before adding a copy; multiple records can link to the same file. Keep local extraction, rendered pages, and scratch calculations in Git-ignored `papers/<paper-id>/work/`.

| Paper | Reading record | Saved notes | Reader-led status |
|---|---|---|---|
| P01 / G01 — Grover 1996 | [Summary, questions, and sources](papers/P01/reading.md) | [2026-09-15 notes](papers/P01/note.md) | Existing notes retained; awaiting the reader's chosen question |
| P02 / G02 — Applying Grover's algorithm to AES | [Summary, questions, and sources; arXiv v1](papers/P02/reading.md) | [N01: reversible AES](papers/P02/notes.md#n01); [N02: in-place LUP tradeoffs](papers/P02/notes.md#n02); [N03: permutation-group S-box synthesis](papers/P02/notes.md#n03) | Q06–Q19 explanations recorded; latest: accumulated quantum-gate operations versus current silicon integration scale |
| P03 / G03 — Implementing Grover oracles for quantum key search on AES and LowMC | [Summary, questions, and sources; corrected 2023 ePrint](papers/P03/reading.md) | [N01：振幅放大与测量成功率](papers/P03/notes.md#n01)；[N02：伪匹配密钥与旋转角](papers/P03/notes.md#n02)；[N03：PLU 分解的非唯一性与稀疏性](papers/P03/notes.md#n03) | Q01–Q16 answered; latest: AES circuit contributions versus inherited MixColumn and parallel-search techniques |
| P06 / G06 — Quantum Circuit Synthesis for AES with Low DW-cost | [贡献、问题与来源；2025-11-27 修订版](papers/P06/reading.md) | 暂无 | Q01–Q10：核心创新、清理折中与量子计算基础；最新：摘要 benchmark 指资源效率新标杆 |

## Later synthesis

- [2026-12-18：形式化验证支撑核心创新（全项目已采纳）](synthesis/formal-verification-2026-12-18.md)：论文给出完整论证，Lean 重点核验关键新增步骤。引用前人成果时核对假设，实现检查与测量结果另列。
- [2026-12-18：第一篇论文以组件为研究单位（已采纳）](synthesis/first-paper-scope-2026-12-18.md)：先比较候选组件的理论问题、已有结果和独立验证条件；具体组件与方法待选。
- [2026-11-23：线性关系与可逆清理调度](synthesis/algebra-aware-cleanup-2026-11-23.md)：截面秩判据、一个 AES 密钥扩展例子及两轮对照实验。
- [2026-11-11：已有指标优化与新评价角度的选题评估](synthesis/route-assessment-2026-11-11.md)：竞争者、已有先例、DW/D²W 的场景区别、推荐问题和首轮验证门槛。

## Workspace conventions

To resume a research choice, start with the dated **决策摘要** in the synthesis notes above: it records the recommendation, decisive evidence, unresolved assumption, and condition for reconsideration.

**Manuscript evidence:** [2026-11-25 candidate claims for the manuscript scaffold](evidence/2026-11-25-manuscript.md) — one author-reported comparison point, one local derivation, and one open question. Use the pinned revision when checking a claim.

**Experiments:** Use [research-experiment](../.agents/skills/research-experiment/SKILL.md) to turn a question into a bounded test. Start in [theory/](theory/README.md) when testing a model's prediction. For benchmarks, reproductions, or exploration, start directly with the [experiment protocol](result/template.md). Keep implementations in [code/](code/README.md) and run records in [result/](result/). Link the result to the synthesis decision it informs, when applicable.

The shared directory and identity rules are in the [research workspace specification](../.agents/skills/research-landscape/references/workspace.md). Use [research-landscape](../.agents/skills/research-landscape/SKILL.md) for breadth and [paper-reading](../.agents/skills/paper-reading/SKILL.md) for interactive depth and selected notes.

The previous `research-landscape/q1-grover-oracle/` outputs were moved into `landscape/`. Paper IDs, bibliography keys, search dates, and scholarly assessments were retained; relative source links were adjusted.

2026-09-28: Moved the four original source files from P01/P02 into the shared `sources/` folder and rebased reading, note, and registry links. SHA256 checks found no byte-identical duplicates; all four file checksums were preserved. Source IDs and version-specific inspection records remain in each paper's `reading.md`.
