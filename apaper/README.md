# Borrowed-Qubit CNOT Research Workspace

Keep the literature evidence, paper reading records, synthesis, models, experiment
code, and results together in `apaper/`. The active project studies all-to-all CNOT
circuits with strictly restored borrowed qubits, plus a separate directed-path CNOT
alternative.

## Landscape

- [Targeted updates and historical literature archive](landscape/report.md)
- [Paper identities, versions, and evidence](landscape/papers.json)
- [Verified bibliography](landscape/references.bib)

The report records the active component problem and its targeted prior-work
updates (2026-12-18 and 2026-12-19). Earlier broader survey material has been
removed from the active report; stable paper identifiers and user-selected reading
notes remain in the archive for citation provenance.

## Current synthesis

- [2026-12-18: first-paper component comparison](synthesis/component-choice-2026-12-18.md) —
  all-to-all CNOT circuits with borrowed qubits; [directed-path alternative](theory/path-cx.md).
- [2026-12-18: component scope decision](synthesis/first-paper-scope-2026-12-18.md) —
  the first paper takes a reversible component as its unit of study.
- [2026-12-18: formal verification policy](synthesis/formal-verification-2026-12-18.md) —
  Lean checks the key new mathematical steps; papers give the full argument.

## Current component results

- [Four-layer normal form and first five-to-four separation](theory/borrowed-normal-form.md)
- [Minimum data size at any depth](theory/borrowed-minimum.md)
- [Exact width and gate thresholds](theory/borrowed-width.md), [budgets](theory/borrowed-budgets.md)
- [Direct-sum factorization](theory/borrowed-factorization.md) and [sharp penalty](theory/borrowed-penalty.md)
- [Feasible-target gate savings](theory/borrowed-tradeoff.md) and [all-deadline projection bound](theory/borrowed-projection.md)
- [Permutations](theory/borrowed-permutation.md) and [five-slot deletion](theory/borrowed-swap.md)
- [Theory evidence map](theory/README.md) and [experiment code guide](code/README.md)
- [2026-12-19 status, experiment index and remaining checks](result/README.md)
- Follow-ups: [near-tight projection bounds](theory/borrowed-surplus.md) and
  [repeated inputs at unrestricted depth](theory/borrowed-many.md)

## Literature and reading archive

The per-paper reading records and original sources are preserved under
`papers/` and `sources/`. They cover the historical symmetric-cipher quantum
resource-estimation literature that informed earlier scoping; they are retained
for citation identity and user-selected notes, not as current project claims.

| Paper | Reading record | Saved notes | Reader-led status |
|---|---|---|---|
| P01 / G01 | [Summary, questions, and sources](papers/P01/reading.md) | [2026-09-15 notes](papers/P01/note.md) | Existing notes retained; awaiting the reader's chosen question |
| P02 / G02 | [Summary, questions, and sources; arXiv v1](papers/P02/reading.md) | [N01](papers/P02/notes.md#n01); [N02](papers/P02/notes.md#n02); [N03](papers/P02/notes.md#n03) | Q06–Q19 explanations recorded |
| P03 / G03 | [Summary, questions, and sources; corrected 2023 ePrint](papers/P03/reading.md) | [N01](papers/P03/notes.md#n01); [N02](papers/P03/notes.md#n02); [N03](papers/P03/notes.md#n03) | Q01–Q16 answered |
| P06 / G06 | [Contribution, questions, and sources; 2025-11-27 revision](papers/P06/reading.md) | None | Q01–Q10 answered |

## Workspace conventions

To resume a research choice, start with the dated **决策摘要** in the synthesis notes
above: it records the recommendation, decisive evidence, unresolved assumption, and
condition for reconsideration.

**Manuscript evidence:** [2026-12-19 component manuscript snapshot](evidence/2026-12-19-component-manuscript.md)
links the current paper scope to component claims, theory evidence and test records.

**Experiments:** Use [research-experiment](../.agents/skills/research-experiment/SKILL.md)
to turn a question into a bounded test. Start in [theory/](theory/README.md) when
testing a model's prediction; for benchmarks, reproductions, or exploration, start
directly with the [experiment protocol](result/template.md). Keep implementations in
[code/](code/README.md) and run records in [result/](result/). Link the result to the
synthesis decision it informs, when applicable.

The shared directory and identity rules are in the
[research workspace specification](../.agents/skills/research-landscape/references/workspace.md).
Use [research-landscape](../.agents/skills/research-landscape/SKILL.md) for breadth and
[paper-reading](../.agents/skills/paper-reading/SKILL.md) for interactive depth and
selected notes.

2026-09-28: Moved the four original source files into the shared `sources/` folder and
rebased reading, note, and registry links; SHA256 checks found no byte-identical
duplicates and all checksums were preserved.
