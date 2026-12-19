# References: borrowed-qubit CNOT circuits

This reading list supports the component study of all-to-all CNOT circuits with
strictly restored borrowed wires and the separate directed-path alternative. It uses
the stable paper IDs and citation keys maintained in the
[workspace registry](../apaper/landscape/papers.json) and
[landscape bibliography](../apaper/landscape/references.bib). Search coverage,
version notes, and evidence limits are recorded in the
[landscape report](../apaper/landscape/report.md).

## Core prior work for the current component

### P47 — minimal CNOT synthesis with zero-initialized workspace

Chaoyang Qin, Jialiang Tang, Xiaohan Shan, and Xiaoming Sun. **On the Complexity of
Minimal CNOT Circuit Synthesis.** Preprint v1, 2026-11-30.
[arXiv:2611.40889](https://arxiv.org/html/2611.40889v1#S4).

Closest exact result: its three-layer normal form, saturation bound and five-data-wire
4→3 example use work bits that start and end in the zero state. Check the workspace
semantics before comparing with arbitrary borrowed inputs.

### P65 — alternating four-part borrowed relay

Yu Li, Guojing Tian, Xiaoyu He, Junhong Nie, Jiadong Zhu, and Xiaoming Sun.
**Preparation of Hamming-Weight-Preserving Quantum States with Log-Depth Quantum
Circuits.** arXiv:2508.14470, v1 2025 / v2 2026.
[arXiv](https://arxiv.org/html/2508.14470v2#Thmlemma8).

Lemma 8 gives the four-part alternating relay on a borrowed wire. The local
four-layer classification starts from arbitrary four-layer matchings, not from that
template alone.

### P64 — asymptotic catalytic workspace tradeoff

Marten Folkertsma, Ian Mertz, Sergii Strelchuk, and Sathyawageeswar Subramanian.
**Fast Cliffords When Your Quantum Memory Is Full.** Preprint, 2026.
[arXiv:2609.40144](https://arxiv.org/html/2609.40144v1#Thmtheorem12).

Gives an asymptotic space–depth tradeoff for reversible binary matrices with catalytic
workspace restored unchanged. Its interface matches arbitrary unknown workspace, but
the constants do not settle small-depth thresholds.

### P71 — space–depth tradeoffs with zero-initialized ancillas

Jiaqing Jiang, Xiaoming Sun, Shang-Hua Teng, Bujiao Wu, Kewen Wu, and Jialin Zhang.
**Optimal Space-Depth Trade-Off of CNOT Circuits in Quantum Logic Synthesis.**
SODA 2020; arXiv v3, 2022. [arXiv:1907.05087](https://ar5iv.labs.arxiv.org/html/1907.05087v3).

Contains zero-initialized workspace constructions and the zero-workspace lower bound
used in the prior-work comparison. Check how an initially unknown work register can
affect the target block before combining statements.

### P72 — CNOT permutation gate counts

Alan Bu, Evan Fan, and Robert Joo. **Minimum Synthesis Cost of CNOT Circuits.**
QIP 2025; [preprint](https://arxiv.org/pdf/2408.07898v1#page=9).

Gives the $3(n-c)$ gate-count formula for permutations with $c$ cycles and a depth
statement for long cycles. The local depth classification concerns arbitrary matching
layers and strict borrowed-wire restoration.

### P81 — identity-extension conjecture

Jens Emil Christensen, Søren Fuglede Jørgensen, Andreas Pavlogiannis, and Jaco van de
Pol. **On Exact Sizes of Minimal CNOT Circuits.** RC 2025;
[arXiv:2503.01467v2](https://arxiv.org/html/2503.01467v2#Thmconjecture2).

Conjecture 2 concerns unrestricted minimum gate count under adjoining identity wires.
Keep that quantifier separate from depth deadlines and from the local four-layer
width/gate thresholds.

### P68 — parallel quantum computation and permutation bounds

Cristopher Moore and Martin Nilsson. **Parallel Quantum Computation and Quantum Codes.**
SIAM J. Comput., 2001; [early preprint](https://arxiv.org/html/quant-ph/9804034v2#S1).

Provides classical parallelization bounds for reversible/permutation circuits that are
used as background for the six-layer upper bound. Its auxiliary-wire initial/final
state conventions differ from the strict borrowed interface.

## Directed-path alternative

### P59 — remote gates on constrained paths

See the [landscape map](../apaper/landscape/report.md#2026-12-18首篇组件选型) for
P59 and the nearby P38–P63 entries. The local directed-path study proves exact
per-edge budget feasibility and Pareto minimal vectors for a rightward adjacent CNOT
chain, with a synthesizer and finite-search cross-checks. Its model excludes reverse
gates and free basis changes; physical hardware claims are outside scope.

## Citation maintenance

Retain exact author lists and publication identities; distinguish conference year from
later online/copyright dates. Record any later revision and the specific
theorem/table used by an experiment. Add numerical comparisons only after checking the
same gate set, workspace semantics, wire-label convention and cost model. Do not treat
this curated selection as evidence that a proposed optimization is novel.
