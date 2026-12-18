# Q1 Grover Oracle Optimization

Research on optimizing quantum circuits for complete Grover key-search oracles against symmetric ciphers in the **Q1 model**.

Q1 allows local quantum computation while queries to the target's secret-key encryption interface remain classical. A reversible implementation of the public cipher with a candidate key in superposition is therefore part of the local attack computation.

This repository starts from direction **D1** of the [post-quantum symmetric cryptography survey](https://github.com/isomoes/paper-plan/blob/23c2b0707c7f9d5c19ed243f119208344dc5307a/docs/research-pq-symmetric/survey.md). AES-128 is the first planned application; AES-192/256 and a second primitive are follow-up comparisons.

## Research question

**First paper (2026-12-18):** A reversible component is the unit of study. The [first study](docs/research-plan.md#component-study) will define a component or family, state a mathematical claim about it, and test the claim against independently checked implementations. The [scope decision](apaper/synthesis/first-paper-scope-2026-12-18.md) leaves the specific component and method open.

**Long-term application:** At a fixed logical-qubit budget, how shallow can a complete AES-128 Grover iteration be? The [full-circuit study](docs/research-plan.md#bottleneck-study) has separate baselines and evidence requirements.

## Formal verification

Lean 4 provides evidence for the **original mathematical contribution**. Give the full argument in the paper, check the key new steps in Lean, and cite established results after checking their assumptions. The [verification policy](docs/research-plan.md#formal-verification-scope) applies across the project. Implementation checks and performance measurements supply separate evidence.

## Implementation environment

**Python + Qiskit** is the selected environment for quantum circuit implementation and optimization experiments (decision: 2026-11-11). Project-specific resource accounting tracks ancilla lifetimes, scheduling, and measurement/feed-forward dependencies. Q# author artifacts serve as reproduction and cross-check baselines. See the [implementation guide](apaper/code/README.md) and [research plan](docs/research-plan.md#implementation-environment).

## Start here

- [Research plan and model](docs/research-plan.md)
- [Annotated paper references and reading order](docs/reference.md)
- [Research workspace: landscape, paper reading, and notes](apaper/README.md)
- [Research landscape: 20 core papers and five routes](apaper/landscape/report.md) (searched 2026-09-27; preliminary coverage)
- [Papers we have read (issue #1)](https://github.com/isomoes/q1-grover-oracle/issues/1)
- [BibTeX bibliography](docs/references.bib)
- [Experiment record template](apaper/result/template.md)
- [Theory and Lean 4 proof evidence](apaper/theory/README.md)
- [Experiment code](apaper/code/README.md)

## Initial milestones

- [x] Adopt the component as the unit of study for the first paper.
- [ ] Compare candidate components with the closest prior work and select a question that can be answered independently.
- [ ] Specify the interface, resource assumptions, and a claim with a worked example and a boundary case.
- [ ] Develop the argument, check the key new theorem or lemma in Lean, and state what an independent implementation should demonstrate.
- [ ] Check correctness and evaluate the component under matched conditions. Release the evidence and reproduction commands.

**Status:** component selection. The [existing Lean library](apaper/theory/README.md) covers transcript matching and signed-basis phase-oracle correctness. The first paper's proof target and component benchmarks are pending.

The companion project, [Quantum Symmetric Distinguishers](https://github.com/isomoes/quantum-symmetric-distinguishers), studies structural distinguishers and the assumptions needed to turn them into attacks.

## License

Original repository material is available under the [MIT License](LICENSE). Linked papers and third-party artifacts retain their own licenses.
