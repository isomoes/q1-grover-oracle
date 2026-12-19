# Research plan: borrowed-qubit CNOT circuits

This plan governs a standalone study of reversible linear transformations implemented
by all-to-all CNOT circuits. The [decision note](../apaper/synthesis/first-paper-scope-2026-12-18.md)
fixes the component as the unit of study; the
[component comparison](../apaper/synthesis/component-choice-2026-12-18.md) records the
selection and its closest prior work.

## Component study

The selected component is an all-to-all CNOT circuit implementing
$(x,y)\mapsto(Mx,y)$ on fixed wire labels. The $n$ data wires carry $x$. The $b$
borrowed wires carry an arbitrary, possibly unknown input $y$, return $y$ exactly,
and leave every data output independent of $y$. A layer is a directed matching:
each wire is incident to at most one CNOT per layer. Depth counts layers and cost
counts CNOTs. Wires may be left idle. There are no phase gates, measurements,
classical feed-forward, free wire permutations, or physical timing assumptions in
this model.

Write $d_b(M)$ for the minimum number of matching layers implementing
$(x,y)\mapsto(Mx,y)$ with $b$ borrowed wires, and similarly let $g^{(d)}_b(M)$ be
the minimum number of CNOTs at a deadline of $d$ layers. The main questions are:

1. For which data widths and borrowed widths can borrowing lower depth at all?
2. What is the first positive deadline at which this happens, and what necessary
   structure must a four-layer circuit have?
3. How many borrowed wires suffice at a fixed deadline, and how does a common gate
   cap change the set of realizable matrices?
4. What is the exact gate cost of eliminating workspace, and how do blocks,
   repeated copies and relaxed deadlines behave?
5. When a target is already implementable in four layers without borrowing, when
   can borrowing strictly lower its gate count?

### Established local results

The [four-layer structure](../apaper/theory/borrowed-normal-form.md) locates the first
possible improvement at five layers down to four. Eliminating the workspace adds at
most one layer and saves at least three gates per necessary borrowed wire; the
coefficient is sharp. The [minimum-size proof](../apaper/theory/borrowed-minimum.md)
also covers deeper circuits: some map benefits from borrowing exactly when $n\ge5$
and $b\ge1$. In particular, the exclusion on at most four data wires imposes no cutoff
on $b$ or depth.

At four layers the [least universal width](../apaper/theory/borrowed-width.md) is
$w(n)=\lfloor n/3\rfloor$, reduced by one for $n=3$, $n=6$ or $n\equiv1\bmod 3$, with
a floor of zero. Under a common cap of $g$ CNOTs, the kth borrowed wire
[strictly enlarges the feasible set](../apaper/theory/borrowed-budgets.md#1-精确门槛)
if and only if $1\le k\le w(n)$ and $2g\ge n+h_k$, with $h_1=18$, $h_2=29$ and
$h_k=13k$ for $k\ge3$. For each feasible $n,k$,
[Minimum.family](../apaper/theory/Q1Grover/Minimum/Separation.lean) gives one target
with the specified depth transition and exact four-layer budget.

The [four-layer direct-sum rule](../apaper/theory/borrowed-factorization.md) separates
arbitrary independent blocks after pooling all identity coordinates. It permits
intermediate gates between blocks. For [one five-wire map](../apaper/theory/borrowed-penalty.md),
$k$ copies require at least $k$ borrowed wires and exactly $12k$ gates at four layers.
At five layers the optimum is $9k$ gates at every width. This proves sharpness for
every $k$.

For a [target already feasible in four layers at the narrower width](../apaper/theory/borrowed-tradeoff.md),
a strict saving in gates is possible for some target exactly when $n\ge8$. The
smallest separating budget is $c=\lceil(n+20)/2\rceil$. For each such $n$ one can fix
a witness whose $k>0$ copies have
[exact minimum gate counts](../apaper/theory/borrowed-projection.md)
$k(c+1)-\min(k,b)$ at four layers and $k(c-3)$ at every longer deadline. Every optimum
at the longer deadlines respects the separate blocks and leaves the borrowed wires
idle. This last conclusion is specific to a family certified by a projection bound.

[Wire permutations](../apaper/theory/borrowed-permutation.md) provide a boundary case:
borrowing never changes their optimum depth. The [five-slot deletion theorem](../apaper/theory/borrowed-swap.md)
also decides feasibility under time-dependent directed connectivity. Keep the latter
result separate from the all-to-all width bound. The [Lean targets](../apaper/theory/README.md#build)
and [experimental audit](../apaper/result/2026-12-18-borrowed-audit/README.md) distinguish
the proofs from finite enumerations, circuit replay and tests of the transformations.
A matching layer is a logical resource here; elapsed depth under a hardware schedule
has separate assumptions.

### Prior work and boundaries

The [targeted prior-work review](../apaper/landscape/report.md#2026-12-18首篇组件选型)
identifies the four-part relay construction (P65) as known. Combining the asymptotic
upper bound with borrowed wires (P64) and the zero-workspace lower bound (P71) already
implies that one wire can help at some size. P47 treats zero-initialized workspace.
Priority for the exact results remains open. Revisit the selection if an equivalent
theorem appears, or if the interface changes to initialized workspace, free wire
permutations or additional gates. The [directed-path CNOT problem](../apaper/theory/path-cx.md)
is a separate alternative with per-edge budgets and nonnegative prices.

For each candidate, state the proposed claim in one sentence, identify the closest
prior result and its assumptions, and give an example that would distinguish the two.
Retire a candidate if the existing result already covers it.

1. **Abstract the component.** Specify the legal inputs, outputs, preserved wires,
   phase convention, and initial and final states of borrowed wires.
2. **Develop the mathematics.** State the assumptions and work through a small example
   and a boundary case. Identify the new inference that carries the claim and select it
   for [formal verification](#formal-verification-scope). Separate proved statements
   from predictions and identify what could falsify a prediction.
3. **Check the implementation.** Test conformance independently of resource
   measurements. Match the interface and cost model when comparing implementations.
   Record the claim, cases, and observable in the
   [experiment record](../apaper/result/template.md) before measuring.

## Formal verification scope

**Project decision, 2026-12-18:** Use Lean 4 to substantiate the central mathematical
contribution. The paper must give a complete argument. Machine checking focuses on the
new theorem, its essential lemmas, and any new step needed to apply an existing result.

| Part of the argument | Evidence to supply |
|---|---|
| Established result | Cite the source and exact result. State its hypotheses and explain why they hold here. |
| Original mathematical step | Give the proof and identify the precise statement to check in Lean. Keep external premises explicit. The step claimed as new must itself be proved. |
| Implementation or performance claim | Supply independent correctness checks and reproducible measurements for the stated cases. A theorem about a model applies to an implementation only to the extent that their correspondence is established. |

Revisit an inherited argument if its assumptions change, a necessary step is missing
or disputed, or that step becomes part of the contribution. Resolve the affected
inference or narrow the claim. Reproving established results or checking the entire
application stack is outside the default scope.

For a claim described as formally verified, link the
[checked declaration and its hypotheses](../apaper/theory/README.md#proof-evidence)
and identify any remaining obligations. Report written proofs, open conjectures, and
experimental observations separately. The
[decision note](../apaper/synthesis/formal-verification-2026-12-18.md) illustrates how
to select a proof target.

## Initial implementation scope

For the first paper, implement the selected component and its independent checks:

- schedule validation for the fixed wire-label interface and arbitrary borrowed inputs;
- exact action checks on Boolean basis states and, with a reference system or selected
  simulator environment, phase/amplitude agreement on small instances;
- independent enumeration of small widths and deadlines, compared with the written
  bounds and Lean-checked finite certificates;
- replay and audit commands for the schedule transformer, witness generators, direct-sum
  factorization, projection lower bound and five-slot deletion solver.

The code, input conventions and commands are specified in the
[implementation guide](../apaper/code/README.md). Pin the gate semantics, ordering and
dependency versions before reporting results. Record each run's protocol, raw outputs
and interpretation in an [experiment record](../apaper/result/template.md).

## Implementation environment

**Decision, 2026-11-11: use Python + Qiskit as the primary quantum circuit implementation environment.**
Python hosts circuit generation, scheduling/optimization algorithms, experiment
orchestration, and result analysis.

**Refinement, 2026-11-23: a project-owned circuit IR in Python is the source of truth for circuits and resources; Qiskit is a validation backend.**
The IR records gates, qubit allocation/release if used, measurements, classically
controlled operations, and quantum and measurement-to-correction dependencies. A
single scheduler over the IR derives full depth, T-depth, and peak width under explicit
gate and latency assumptions. Qiskit does not model qubit lifetimes (`num_qubits`
counts wires) or measurement/feed-forward latency (`QuantumCircuit.depth()` counts gate
layers), so its native metrics are not reported as results.

The current component model is a fixed-wire, phase-free CNOT model. It uses exact
Boolean action checks and closed-form enumerations; the locked Qiskit environment is
used only for small amplitude cross-checks where specified. Keep the model, the
implementation tests and any separate larger-circuit study identifiable in experiment
records.

## Baselines and proposed experiments

Select the component baseline from work with a matching specification. For the
all-to-all borrowed-qubit problem, the nearest comparators are:

| Source | Role | Evidence needed |
|---|---|---|
| P47 Qin et al., 2026 preprint | Zero-initialized workspace benchmark | Check the three-layer normal form, the five-data-wire 4→3 example, and the difference between zero and arbitrary borrowed inputs. |
| P65 Li et al., 2025/2026 preprints | Relay construction | Check the four-part borrowed-wire relay and its assumptions; do not attribute arbitrary four-layer classification to it. |
| P64 Folkertsma et al., 2026 preprint | Asymptotic workspace tradeoff | Compare the catalytic/borrowed interface and reproduce the stated asymptotics only where appropriate. |
| P71 Jiang et al., SODA 2020 / 2022 v3 | Zero-initialized space–depth bounds | Check the input/output dependence condition and the zero-workspace lower bound. |
| P72 Bu, Fan, Joo, QIP 2025 | Permutation gate counts | Compare fixed-label, fixed-depth questions with the unrestricted permutation results. |
| P81 Christensen et al., 2025 | Identity-extension conjecture | Keep the unrestricted minimum-gate question separate from the four-layer deadline results. |

Record each source's version, statement location, hypotheses and whether it was
independently checked. Do not claim priority from a finite search or from a local
theorem alone.

### Small-width and boundary experiments

1. **Reproduce small censuses.** Enumerate all reversible matrices for the selected
   small widths, classify earliest depth and minimum gate counts under zero versus
   borrowed workspace, and record canonical witnesses and schedules.
2. **Cross-check classification by independent route.** Regenerate necessary shapes,
   reconstruct four-layer schedules, and compare counts against the Lean-certified
   certificates and the written normal form.
3. **Test transformations.** For supplied schedules, check action preservation,
   borrowed-wire restoration, layer validity, gate-count bounds and conversion to a
   data-only schedule. Include invalid-input rejection and boundary cases such as
   sparse and dense schedules.
4. **Test the direct-sum, tradeoff and projection statements.** Check block
   factorization, budget allocation and lower-bound certificates on finite instances,
   plus the exact per-copy formulas and the isolation of optimal schedules.
5. **Test permutations and deletion.** Enumerate small fixed-label permutations,
   compare exact depths with the 0/3/6 classification, and test the five-slot deletion
   criterion under directed permissions and nonnegative prices.

After these component studies, keep any wider or application-specific question as a
separate project: its inputs, baselines and validation obligations must be stated
independently before measuring.

## Resource accounting

Record the applicable quantities for each component implementation. Separate measured
component claims from any larger-circuit scope.

| Quantity | Definition or reporting rule |
|---|---|
| Data wires $n$ | Number of fixed input/output data wires |
| Borrowed wires $b$ | Number of extra wires whose arbitrary inputs must be restored exactly |
| Matching depth $d$ | Number of directed-matching CNOT layers |
| Gate count $g$ | Total CNOTs, with distribution across layers if relevant |
| Width | Total wires used, including declared borrowed positions; do not report Qiskit's wire count as a lifetime-aware width |
| Endpoints | For each wire or block, count gate endpoints used in lower-bound arguments |
| D×W | Compute from the same component instance and model when reported |
| Physical cost | Out of scope for this model; state separate error-correction and timing assumptions if ever added |

For a unitary compute–mark–uncompute construction, keep gate counts and depth as
separate quantities. For the current component, report the exact model parameters
$n,b,d,g$ and the counted schedule, not Qiskit's native metrics.

## Completion criteria for the first research result

The component result should stand on its own if application tables are removed. State
the contribution relative to the closest work, supply a checkable argument or
construction, and publish independent correctness checks and reproducible measurements
for the claimed cases. An optimality claim requires a matching bound in the same model.
A method that automates a manual step should document the remaining manual choices and
demonstrate its scope across instances.

For each core claim, identify the new step, its evidence, and what remains outside the
[verified scope](#formal-verification-scope). Report any integration experiment
separately. Claims about a separate full circuit require evidence at that scope.

## Evidence for claims about larger circuits

If a later project studies a larger circuit, pursue either of two claims:

- **Best known under stated constraints.** A new construction lowers full depth
  against the strongest matched baselines at a justified budget or over a budget
  range. Use an ablation and a gate-level trace to show which formerly serial work is
  avoided, then quantify the effect on the stated overall cost metric. Refresh the
  comparison before claiming a record.
- **Optimal or near-optimal in a stated model.** Give a lower bound $L(B)$ that applies
  to every implementation in a family covering relevant competing designs, and an
  attainable depth $U(B)$ in the same family. Report the gap in
  $L(B)\le d^*_{\mathcal F}(B)\le U(B)$. Equality certifies optimality only in that
  family. A local result does not bound a larger circuit without a proof accounting
  for overlap across windows.

For either claim, publish independent correctness evidence, the schedules and any
bound certificates, one command per experiment, locked dependencies, raw counts, and a
machine-readable frontier including regressions. Distinguish author-reported,
reproduced and newly constructed points. A missing baseline or a local saving that
vanishes after integration is a result to document, not evidence of a larger record.

## Related standalone direction

The [directed-path CNOT problem](../apaper/theory/path-cx.md) restricts every gate to
a rightward adjacent edge on a fixed chain. It has its own exact per-edge budget
criterion, Pareto frontier, synthesizer and independent tests. It is kept separate
from the all-to-all depth and width results.
