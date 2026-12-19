# Experiment Code

Circuit implementations, experiment scripts, and resource-analysis code.

## Implementation environment

**Decision, 2026-11-11: Python + Qiskit is the primary environment for quantum circuit implementation.**
**Refinement, 2026-11-23: a project-owned circuit IR is the source of truth for circuits and resources; Qiskit is a validation backend** (see the [research plan](../../docs/research-plan.md#implementation-environment)).

| Component | Responsibility |
|---|---|
| Python | Host language: circuit generation, optimization and scheduling algorithms, parameter sweeps, and result analysis |
| Project circuit IR | Source of truth: gates, qubit `alloc`/`free`, measurements, classically controlled operations, and quantum and measurement-to-correction dependency edges |
| Scheduler and resource accounting | Single schedule over the IR: full depth, T-depth, peak width, gate-family counts, and measurement/feed-forward costs under stated latency assumptions |
| Classical reversible simulator | Basis-state functional checks of reversible components: truth tables, fixed-label actions, and exact borrowed-wire restoration |
| Qiskit (export backend) | Phase-sensitive validation on small instances with a selected simulator, including measurement-dependent corrections via dynamic circuits |
| Q# author artifacts | Published-baseline reproduction (pinned classic QDK toolchain) and cross-checks against the IR implementation |
| Qualtran (optional) | Independent cross-check of T-count and qubit counts for exported components |

The [first study](../../docs/research-plan.md#component-study) evaluates a reversible component independently. Record the component boundary and any workspace supplied by the caller. Use the same resource assumptions for the baseline and the candidate.

### All-to-all CNOT

For the [selected component](../synthesis/component-choice-2026-12-18.md),
use [cap.py](borrowed_depth/cap.py) from the repository root. The input
is an existing schedule of zero to four layers in execution order. A layer
contains disjoint `(control, target)` pairs. Use ordinary lists or tuples at
all three levels and nonnegative integer counts and indices. Data wires are
`0` through `n-1`; the `b` borrowed wires follow. Their inputs are arbitrary
and must be restored exactly. Data outputs must be independent of those
inputs. `compress` checks these conditions and raises `ValueError` on an
invalid schedule. The transformation and examples need only Python.

```python
from apaper.code.borrowed_depth.cap import cap_width, compress, first_cost, witness
from apaper.code.borrowed_depth.tighten import worst

assert (worst(9), worst(10)) == (3, 2)
assert [first_cost(9, k) for k in range(1, 5)] == [14, 19, 24, None]
assert [cap_width(9, g) for g in (13, 14, 18, 19, 23, 24)] == [0, 1, 1, 2, 2, 3]

layers = witness(5, 1)
result = compress(5, 1, layers)
assert (result.borrowed, result.relays) == (1, 1)
assert (len(result.four), sum(map(len, result.four))) == (4, 12)
assert (len(result.data), sum(map(len, result.data))) == (5, 9)

# A spare data wire can serve as the relay if restored for every input.
assert compress(6, 0, layers).borrowed == 0
```

`worst(n)` gives the exact universal borrowing budget without a gate cap.
`cap_width(n,g)` gives it for at most `g` CNOTs. For `k >= 1`,
`first_cost(n,k)` gives the first gate cap at which the kth borrowed wire
adds a realizable map, or `None` if the step never occurs. `witness(n,k)`
builds a four-layer example attaining that threshold, and raises `ValueError`
for an unavailable step. These [class bounds](../theory/borrowed-budgets.md)
do not determine the optimum for each matrix.

`compress(n,b,layers)` returns an immutable record:

- `.four` uses at most four layers and no more gates than the input.
  `.borrowed` counts the consecutive borrowed wires starting at `n` in this
  output. For `g` input gates it is at most `min(b, cap_width(n,g))`.
- `.data` is a second implementation on the data wires alone, using at most
  five layers. Its gate count is at most `g - 3*result.relays`.
  `.relays` counts alternating paths extracted **before** width reduction.
  Inputs of at most three layers need no extra layer.

Both schedules implement the same data action. Pad unused borrowed positions
with identity when comparing complete registers. For the example above,
the direct elimination uses nine gates; a separate [optimal five-layer
circuit](../theory/borrowed-normal-form.md#7-五线紧例) uses eight. The
[implementation tests](../result/2026-12-18-borrowed-cap/README.md) also
include cases with a narrower realization than `.four`.

For a fixed target that already fits in four layers, the first budget at
which borrowing can save a gate is a different quantity. The [witness
constructor](borrowed_depth/tradeoff/family.py) fixes the same map at every
width and deadline. `n` counts data wires **per copy**; `k` counts copies
and `b` is their shared pool of borrowed wires. `None` denotes infeasibility.

```python
from apaper.code.borrowed_depth.tradeoff.family import first_budget, optimum, schedule
from apaper.code.borrowed_depth.direct_sum.factor import factor
from apaper.code.borrowed_depth.projection.bounds import lower_bound

assert [first_budget(n) for n in (7, 8, 9)] == [None, 14, 15]
assert [optimum(8, 3, 2, d) for d in (3, 4, 5, 40)] == [None, 43, 33, 33]
table = schedule(8, 3, 2, 4)
assert sum(map(len, table)) == 43
parts = factor(26, table)  # total width, including the two borrowed positions
assert len(parts.cores) == 3 and sum(map(len, parts.borrowed)) == 2
assert sum(map(len, parts.layers)) == 43

# Inverse transpose of the eight-wire map, selecting columns 1, 2 and 3.
assert lower_bound([39, 34, 36, 46, 59, 14, 92, 164], 14) == 11
```

`factor` computes blocks from the final matrix, pools independent identity
coordinates and returns a four-slot schedule on the original labels.
`lower_bound` evaluates one specified mask. Its value can fall short of the
optimum. The [exact formulas](../theory/borrowed-projection.md) apply to the
constructor's family. The comparisons below separate proof, finite search,
and implementation tests.

| Task | Code and evidence |
|---|---|
| Transform a supplied schedule | [normalize](borrowed_depth/normalize.py) extracts the two relay types. [tighten](borrowed_depth/tighten.py) handles width exceptions, [budget](borrowed_depth/budget.py) counts repeated endpoints and [local_moves](borrowed_depth/local_moves.py) handles the first two steps. Call `compress` for the complete validation and final bound. |
| Enumerate small matrices and check phases | [search](borrowed_depth/search.py), [census](borrowed_depth/census.py), [coherent](borrowed_depth/coherent.py) and the [five-wire record](../result/2026-12-18-borrowed-depth/README.md). Only the amplitude check uses the [locked simulator environment](path_cx/requirements.txt). |
| Cross-check the five-wire classification | [check_five.py](borrowed_depth/check_five.py) uses the [256 necessary shapes](../result/2026-12-18-borrowed-depth/canonical-protocol.md) and full truth tables. Run it separately from the three historical replays. |
| Rule out smaller registers at any depth | [minimum/](borrowed_depth/minimum/) enumerates the small cases and generates [coverage data](../theory/Q1Grover/Minimum/CoverData.lean). [Proof and replay](../result/2026-12-18-borrowed-minimum/README.md) include the five-layer exclusions with arbitrary external width. |
| Factor a four-layer circuit | [factor.py](borrowed_depth/direct_sum/factor.py) and [independent checks](../result/2026-12-18-borrowed-direct-sum/README.md) of the matching, action, allocation and gate count. |
| Compare four and five layers | [Endpoint counts](../result/2026-12-18-borrowed-penalty/README.md) for the five-wire orbit attaining the exact $3k$ difference. |
| Compare widths for one matrix | [tradeoff/](borrowed_depth/tradeoff/) contains the exploratory search, [batched certificates](../result/2026-12-18-borrowed-tradeoff/README.md), and constructions for every $n\ge8$. [regional.py](borrowed_depth/regional.py) tests matchings on all data wires. |
| Check an unrestricted lower bound | [bounds.py](borrowed_depth/projection/bounds.py), [all small matrices and shortest-word tests](../result/2026-12-18-borrowed-projection/README.md) and [read-only audit](borrowed_depth/projection/audit.py). |
| Regenerate finite witnesses | [Profiles](../result/2026-12-18-borrowed-profile/README.md) and [two-relay cases](../result/2026-12-18-borrowed-pair/README.md#最终证书与精确第二级) give the generator commands. Their output is checked in the [Lean target](../theory/Q1GroverTest/Borrowed.lean). |
| Reconstruct the study | The [audit instructions](../result/2026-12-18-borrowed-audit/README.md) separate [earlier snapshots](borrowed_depth/check_audit.py), [eight-entry verification](borrowed_depth/verification/audit.py) and later calculations. Use a fresh output directory name. |

**Machine limits.** For experiments use
`bash apaper/code/borrowed_depth/verification/limited.sh NEW_DIR WALL_SECONDS LIMIT_MiB COMMAND [ARG...]`
from the repository root. Drivers that invoke it themselves must run directly.
The runner checks actual host and ancestor headroom, reserves at least half
the physical memory and enforces one process group at a time with no swap.
It stops on pressure or missing counters. Treat a refusal as a stop condition.
Do not run the original parallel exploration or unpartitioned nine-wire proof.
See [serial controls](../result/2026-12-18-borrowed-audit/limits-02/README.md).

### Wire permutations

`p[i]` is the input label required at output `i`. Include all borrowed
positions as fixed points of `p`. The [all-to-all constructor](borrowed_depth/permutation/schedule.py)
uses no additional wires. Its depth is 0 for the identity, 3 for every
other involution and 6 otherwise. The [proof](../theory/borrowed-permutation.md)
and [finite checks](../result/2026-12-18-borrowed-permutation/README.md) are separate.

For up to five slots, [swap/solve.py](borrowed_depth/swap/solve.py) can
synthesize a schedule under directed permissions or delete gates from an
existing schedule. Slot order and empty slots are preserved. Permissions
within a slot may conflict; the selected gates must be disjoint.

```python
from apaper.code.borrowed_depth.permutation.schedule import synthesize as permute
from apaper.code.borrowed_depth.swap.solve import extract, synthesize

assert len(permute([1, 2, 3, 0])) == 6
f, r = (0, 1), (1, 0)
p = [1, 0, 2]  # exchange the first two wires and restore the third
assert synthesize(p, [[f], [f], [r], [r], [r]]) is None
plan = synthesize(p, [[f, r]] * 5)
assert (plan.cost, plan.minimal_count) == (3, 20)

# Three possible first gates. Keep the least expensive one in its slot.
word = [[f], [f], [f], [r], [f]]
best = extract(p, word, prices=[[7], [1], [5], [2], [3]])
assert best.layers == ((), (f,), (), (r,), (f,))
assert (best.cost, best.minimal_count) == (6, 3)
```

Use plain lists or tuples. Optional nonnegative integer prices follow the
same slot and edge order; the default is one per gate. `minimal_count`
counts all inclusion-minimal schedules, including higher-priced ones.
`synthesize` returns `None` if the permissions are infeasible. `extract`
validates the input action and all matchings before choosing a cheapest
subschedule. Invalid inputs raise `ValueError`. The [five-slot criterion](../theory/borrowed-swap.md)
can fail at six slots; see the [directed examples and tests](../result/2026-12-18-borrowed-swap/README.md).

### Directed-path CNOT

The [component protocol and results](../result/2026-12-18-path-cx/README.md) include
setup commands and a [dependency lock](path_cx/requirements.txt). The fixed-wire
IR is a tuple of edge indices in execution order: `i` means `CX(i → i+1)`.
All d+1 wires stay live. Only these CNOTs are charged.

From the repository root, use `Z` for a zero relay, `P` for a plus relay and
`D` for an arbitrary borrowed wire. Each is returned in its original state.
`budget` and `prices` are optional vectors of d nonnegative integers. Ties
in cost are resolved by gate count, then by center key.

```python
from apaper.code.path_cx.solve import solve, minimal_centers

best = solve("PZD", prices=(3, 1, 1, 1))
assert (best.cost, len(best.word)) == (13, 11)
limited = solve("PZD", prices=(3, 1, 1, 1), budget=(4, 4, 2, 4))
assert (limited.cost, len(limited.word)) == (14, 10)
conflict = solve("PPZZ", budget=(4, 2, 4, 2, 4))
assert conflict.edges == (1, 3) and conflict.required == (4, 4)
assert list(minimal_centers("PPZZ")) == [("E", 0), ("E", 4)]
```

In the last case edge 1 or edge 3 needs at least four uses. A conflict
identifies a violated necessary condition. Other conditions can also fail.

- [solve.py](path_cx/solve.py) returns a minimum-cost gate list within the caps or a conflict involving one or two edges. `minimal_centers` lists the unconstrained Pareto representatives.
- [synthesis.py](path_cx/synthesis.py) scans costs and emits the [two center constructions](../theory/path-cx.md). Use exact nonnegative integer prices for reproducible comparisons.
- [search.py](path_cx/search.py) searches binary matrices without using the construction or its lower bounds.
- [check.py](path_cx/check.py) replays logical labels and compares complex amplitudes with Bell references. Preparation and reference wires are outside the counted circuit.
- [audit.py](path_cx/audit.py) rechecks the run summary, compact frontier formula, budget decisions and weighted choices.
- [check_solver.py](path_cx/check_solver.py) checks joint budget and price choices and obstruction certificates against the archived search profiles.
- [order.py](path_cx/order.py) replays the shortest witnesses for [the comparison using only zero or only plus promises](../result/2026-12-18-path-cx-order/README.md).

Record compiler/transpiler settings, decomposition rules, and random seeds with each experiment. The later application study and its scheduler need separate setup.

## Resource-accounting conventions

Follow the [research plan](../../docs/research-plan.md#resource-accounting), with these implementation requirements:

- Report the component parameters directly: data wires $n$, borrowed wires $b$, matching depth $d$, total CNOT count $g$, and any per-wire or per-block counts used in a bound.
- A layer is a directed matching on fixed wire labels; reject schedules with conflicting endpoints in a layer or invalid wire indices. Do not report Qiskit's `num_qubits` or `QuantumCircuit.depth()` as component width or depth results.
- When a transformation returns both a four-layer schedule and a data-only schedule, report each schedule separately, including gate counts, borrowed-wire count and layer count.
- If a later experiment uses the project IR with qubit lifetimes, measurements or Clifford+T decompositions, state those assumptions explicitly and keep its metrics separate from the fixed-wire CNOT model. Export to Qiskit without hidden optimizing passes for any validated small instance.
- Report finite-search counts, implementation test outcomes and checked-model theorems in separate columns or sections. Keep gate lists, witnesses and resource tables available for independent inspection.
- Distinguish logical matching layers from physical elapsed time; no hardware timing claim follows from the model without a separate schedule.

## Baseline reproduction and validation

For a component comparison, pin the closest implementation with the same fixed-label interface and workspace semantics. Check the specified action and exact borrowed-wire restoration before interpreting any depth or gate-count difference.

Use [formal verification](../../docs/research-plan.md#formal-verification-scope) for the key mathematical claim. When a test relies on a theorem, link its [declaration](../theory/README.md#proof-evidence), explain how the tested case meets its hypotheses, and identify any unchecked translation from model to code. Keep implementation checks and measurements independent. Routine tests and baseline reproductions need no new Lean proof.

### Component validation

1. Pin the comparison baseline from work with the same fixed-label interface, workspace semantics and matching-layer rule. Record its paper version and exact table or statement before attributing a difference.
2. Check the action on all Boolean inputs for small widths, or on an exhaustive truth table / independent algebraic check, and verify that every borrowed wire is restored for arbitrary initial values.
3. For small quantum instances, cross-check amplitudes on a reference system or with the locked simulator environment, including relative phases where the model includes phases. Keep functional checks and amplitude checks separate in the experiment record.
4. Test invalid-input rejection, schedule validation and boundary cases (empty layers, idle wires, repeated gates, narrower-than-declared realizations, directed permissions) for each transformation or synthesizer.

The current component is phase-free and fixed-wire; full state-vector simulation of a larger application is neither needed nor used as evidence. Follow the [research plan](../../docs/research-plan.md#initial-implementation-scope) for scope and record the model parameters and raw outputs in each experiment.

## Experiment records

Keep implementations, run scripts, and analysis scripts under `apaper/code/`. Store each run's protocol, raw outputs, and interpretation in [result/](../result/). In the [experiment record](../result/template.md), identify the `apaper/code/` entry point and give the exact command and working directory.
