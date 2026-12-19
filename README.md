# Borrowed-Qubit CNOT Circuit Optimization

Research on reversible linear transformations implemented by all-to-all CNOT circuits
with a workspace of unknown initial state that must be returned exactly. A layer is
a directed matching on fixed wire labels; each CNOT is counted once.

## Research question

The [comparison of seven candidates](apaper/synthesis/component-choice-2026-12-18.md)
selects **all-to-all CNOT circuits with borrowed qubits**. For a matrix $M$, the
interface is $(x,y)\mapsto(Mx,y)$ on fixed wire labels, where $y$ is an arbitrary
borrowed input restored wire by wire. The [component study](docs/research-plan.md#component-study)
asks when borrowing can first reduce the number of parallel layers, how many
borrowed wires suffice, and how the optimal gate count compares under a fixed
deadline.

**Five data wires and one borrowed wire suffice.** [At any depth](apaper/theory/borrowed-minimum.md),
borrowing can shorten some circuit exactly when $n\ge5$ and $b\ge1$, where $n$ counts
data wires and $b$ counts borrowed wires. The first improvement is
[five layers to four](apaper/theory/borrowed-normal-form.md#7-五线紧例). Through three
layers, deleting every gate incident to a borrowed wire preserves the data operation.
[Wire permutations](apaper/theory/borrowed-permutation.md) have minimum depth 0, 3 or 6
regardless of $b$.

At depth four and a common cap of $g$ CNOTs, the kth borrowed wire adds at least one
realizable map precisely when $1\le k\le w(n)$ and $2g\ge n+h_k$, with $h_1=18$,
$h_2=29$, $h_k=13k$ for $k\ge3$. See the [exact width $w(n)$](apaper/theory/borrowed-width.md#精确公式)
and [gate thresholds](apaper/theory/borrowed-budgets.md#1-精确门槛). For nine data wires,
the three steps occur at 14, 19 and 24 gates.

**Eight data wires are needed to save gates at the same four-layer deadline.** If the
target already fits in four layers at the smaller width, borrowing can lower its gate
count for some target exactly when $n\ge8$. The [first such budget](apaper/theory/borrowed-tradeoff.md)
is $\lceil(n+20)/2\rceil$. One eight-wire example takes 15 gates without borrowing,
14 with one borrowed wire, and 11 at any deadline of five or more layers. Its
[exact costs for repeated copies](apaper/theory/borrowed-projection.md) allow gates
between copies.

## Formal verification

Lean 4 provides evidence for the **original mathematical contribution**. Give the full
argument in the paper, check the key new steps in Lean, and cite established results
after checking their assumptions. The [verification policy](docs/research-plan.md#formal-verification-scope)
applies across the project. Implementation checks and independent enumerations supply
separate evidence.

## Implementation environment

**Python + Qiskit** is the selected environment for quantum circuit implementation and
optimization experiments (decision: 2026-11-11). The project-owned circuit IR in Python
is the source of truth for circuits and resources; Qiskit is a validation backend. See
the [implementation guide](apaper/code/README.md) and [research plan](docs/research-plan.md#implementation-environment).

## Start here

- [Research plan and model](docs/research-plan.md)
- [Annotated references for the component study](docs/reference.md)
- [Research workspace and synthesis notes](apaper/README.md)
- [Research landscape: targeted updates and historical literature archive](apaper/landscape/report.md)
- [Theory and Lean 4 proof evidence](apaper/theory/README.md)
- [Experiment code](apaper/code/README.md)
- [Experiment records, verification status and next steps](apaper/result/README.md)
- [Experiment record template](apaper/result/template.md)

## Initial milestones

- [x] Adopt the component as the unit of study for the first paper.
- [x] Compare candidate components with the closest prior work and select a question that can be answered independently.
- [x] Specify the [interface and necessary structure](apaper/theory/borrowed-normal-form.md), and [rule out smaller data registers at every depth](apaper/theory/Q1Grover/Minimum/Separation.lean).
- [x] Check the depth, width and gate bounds in [Lean](apaper/theory/README.md#all-to-all-cnot).
- [x] Provide a [schedule transformer](apaper/code/README.md#all-to-all-cnot) for existing circuits of up to four layers.
- [x] Prove the [four-layer direct-sum rule](apaper/theory/borrowed-factorization.md), the [sharp cost of removing workspace](apaper/theory/borrowed-penalty.md), and the [first saving on a feasible target](apaper/theory/borrowed-tradeoff.md).
- [x] Classify wire permutations and [extract a minimum-cost schedule by deletion](apaper/code/README.md#wire-permutations) through five slots.
- [x] Run an [independent small-width census](apaper/result/2026-12-18-borrowed-depth/README.md) and [replay the recorded outputs](apaper/result/2026-12-18-borrowed-audit/README.md#程序重放).
- [ ] Complete the [batched certificate checks and clean rebuild of all eight proof targets](apaper/result/2026-12-18-borrowed-audit/README.md#分批核验进度).
- [ ] Resolve priority and publication fit.
- [ ] Turn the [manuscript outline](tex/index.tex) into a complete argument with [claim-level evidence](apaper/evidence/2026-12-19-component-manuscript.md).

**Status:** The [prior-work review](apaper/landscape/report.md#2026-12-18首篇组件选型)
identifies an existing relay construction and asymptotic results that already imply an
advantage with one borrowed wire at unspecified size. The new bounds concern the first
useful depth and the exact budgets for the whole class. The
[directed-path study](apaper/theory/path-cx.md) remains a separate alternative. Neither
study establishes a hardware speedup or an estimate for a larger application circuit.

The literature map also retains a dated historical archive from earlier, broader
scoping. Current research claims are the component results linked above.

## License

Original repository material is available under the [MIT License](LICENSE).
Linked papers and third-party artifacts retain their own licenses.
