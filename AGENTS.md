# Borrowed-Qubit CNOT Circuit Optimization: Agent Guide

Research on all-to-all CNOT circuits with strictly restored borrowed qubits,
and on the separate directed-path CNOT alternative. See the
[project overview](README.md) for scope and status.

## Project navigation

Read the linked documents when relevant to the task; do not load everything upfront.

| Location | Purpose / entry point |
| --- | --- |
| `docs/` | [Research plan and component model](docs/research-plan.md); [annotated references](docs/reference.md); [bibliography](docs/references.bib). |
| `apaper/` | Research workspace and synthesis notes. Start with its [index](apaper/README.md). |
| `apaper/landscape/` | [Targeted updates and historical literature archive](apaper/landscape/report.md), [paper registry](apaper/landscape/papers.json), and bibliography. |
| `apaper/papers/` | Per-paper reading records and selected notes, organized by stable paper ID. |
| `apaper/sources/` | Shared original papers and supporting sources. |
| `apaper/theory/` | [Mathematical models and Lean 4 proof evidence](apaper/theory/README.md). |
| `apaper/code/` | [Circuit implementations and experiment code](apaper/code/README.md). |
| `tex/` | IACR conference manuscript (`index.tex`, Springer LNCS `llncs` + `splncs04`); build with `latexmk` inside `tex/`. |
| `apaper/result/` | Experiment records and artifacts; follow [research-experiment](.agents/skills/research-experiment/SKILL.md) and use the [experiment template](apaper/result/template.md). |
| `.agents/skills/` | Local skill instructions and supporting guides. |
| `opencode.json` | [Project agent configuration](opencode.json). |

## Shared conventions

- Keep this guide in English; follow the user's language for discussion and notes.
- Before organizing literature outputs, read the [workspace rules](.agents/skills/research-landscape/references/workspace.md).
- Before updating reading records, read the [record conventions](.agents/skills/paper-reading/references/records.md).
- Preserve existing paper IDs, citation keys, source versions, and user-selected notes. Keep navigation current in the workspace index.
- Follow the [formal verification scope](docs/research-plan.md#formal-verification-scope): use Lean for the key new inference supporting a core contribution. Cite established results and check their premises. Distinguish checked theorems from implementation tests.
- Follow the research plan for component correctness, fixed interfaces, and matched resource comparisons; distinguish literature claims from results reproduced here.
- Inspect `git status --short` before editing and preserve unrelated work. Keep this file as a navigation guide; put detailed rules and progress in the linked documents.
- The Lean namespace and several internal file names retain the historical `Q1Grover` prefix. They are stable identifiers for the verified build and do not indicate a change of scope.
