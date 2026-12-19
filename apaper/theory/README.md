# Theory

This directory holds mathematical models, written arguments, and Lean 4 proofs.
Under the [project policy](../../docs/research-plan.md#formal-verification-scope),
formal verification supplies evidence for the central new mathematical steps.
The [legacy note](foundation.md) records that earlier full-application interfaces are outside the current component scope.

## Proof evidence

### All-to-all CNOT

The [first paper](../../docs/research-plan.md#component-study) asks when an
arbitrary, exactly restored workspace first reduces CNOT depth. A layer is
a directed matching on fixed wire labels. The interface is
$(x,y)\mapsto(Mx,y)$ for **every** input. Start with the
[five-wire example](borrowed-normal-form.md#7-五线紧例) and the
[exact threshold table](borrowed-budgets.md#1-精确门槛).

| Question | Argument and primary Lean entry points |
|---|---|
| Why can four layers save at most one? | [Normal form and scheduling](borrowed-normal-form.md). In `Q1Grover.Borrowed`, [Protected.shape](Q1Grover/BorrowedTrace.lean) forces an alternating relay. [three_delete and four_to_five](Q1Grover/BorrowedDepth.lean) remove the workspace. [separation_lower and threshold_witness](Q1Grover/BorrowedThreshold.lean) establish minimality for a four-layer deadline. |
| Could a smaller register benefit at greater depth? | [Minimum size at any depth](borrowed-minimum.md). [Minimum.small, first, minimum and family](Q1Grover/Minimum/Separation.lean) give the exact existence criterion $n\ge5,\ b\ge1$, with earliest deadline four. [Small-register coverage and exclusions](../result/2026-12-18-borrowed-minimum/README.md) use no cutoff on borrowed width. |
| Can parallel components share a wire? | [Two-layer projections](borrowed-blocks.md) and [direct sums](borrowed-direct-sum.md). [Copies.threshold](Q1Grover/BorrowedBlocks.lean) and [Copies.optimal_cost](Q1Grover/BorrowedFiveParallel.lean) cover arbitrary copies of the first five-wire example. The extension to mixtures of all 16 orbits and the [count of minimum-gate schedules](borrowed-direct-sum.md#最少门数的门表有多少份) use separate finite program checks. |
| How much workspace suffices at four layers? | [Exact width for every n](borrowed-width.md), including the [six-wire exception](borrowed-six.md). [Combine.Hard.add](Q1Grover/BorrowedCombine.lean) makes the external-wire lower bounds additive. [exact_width](Q1Grover/BorrowedExact.lean) and [threshold_iff, depth_jump, strict_step](Q1Grover/BorrowedSpectrum.lean) use checked finite blocks. The [longer cycle construction](borrowed-cycles.md) is a separate written argument. |
| What changes under a gate cap? | [Joint bounds](borrowed-budgets.md) and [the first two steps](borrowed-low-width.md). [cap_family, cap_step, cap_universal, cap_jump](Q1Grover/BorrowedCap.lean) give the exact class boundary at every cap. [Ambient.FourCost.eliminate_at_cap](Q1Grover/BorrowedDeadline.lean) and [Sharp.penalty](Q1Grover/BorrowedPenalty.lean) give the gate saving and its sharp coefficient. |
| What if the blocks are arbitrary? | [Four-layer factorization](borrowed-factorization.md). Pool the independent identity coordinates via [remove_identities](Q1Grover/DirectSum/Pool.lean). [budget_iff and optimal](Q1Grover/DirectSum/Budget.lean) separate the two budgets and exclude gates between augmented blocks in every optimum; [batch_iff and staircase](Q1Grover/DirectSum/Batch.lean) handle batches. See [finite checks](../result/2026-12-18-borrowed-direct-sum/README.md). |
| Is the saving of three gates per wire sharp at every width? | [The five-wire orbit 7](borrowed-penalty.md). [Penalty.sharp](Q1Grover/Penalty/Sharpness.lean) gives $12k$ gates and at least $k$ borrowed positions at four layers, $9k$ gates at five with arbitrary width. See the [endpoint count](../result/2026-12-18-borrowed-penalty/README.md). |
| When can a feasible target first save gates? | [Individual matrices](borrowed-tradeoff.md). [Gap.lower](Q1Grover/Tradeoff/Lower.lean) and [Tradeoff.first, exact_minimum and first_borrow](Q1Grover/Tradeoff/First.lean) give $n\ge8$ and the minimum separation budget $\lceil(n+20)/2\rceil$. The [two finite certificates](../result/2026-12-18-borrowed-tradeoff/README.md) use disjoint batches. |
| Does relaxing the deadline further help? | For one witness family the [projection bound](borrowed-projection.md) closes the gap for all deadlines and copy counts. [Certificate.lower](Q1Grover/Projection/Charge.lean), [full_curve](Q1Grover/Projection/Deadline.lean) and [rigid_family](Q1Grover/Projection/Rigidity.lean) give the bound, the exact costs and isolation of every unrestricted optimum. See [tests](../result/2026-12-18-borrowed-projection/README.md). |
| Can borrowing shorten a permutation? | [Permutation depth](borrowed-permutation.md) is always 0, 3 or 6. [Permutation.exact_depth and stable](Q1Grover/Permutation/Depth.lean) cover every fixed-label permutation and every borrowed width. See the [finite checks](../result/2026-12-18-borrowed-permutation/README.md). |
| Can we keep original slots and gate directions? | [Five-slot deletion](borrowed-swap.md). [Swap.extract, temporal_iff, static_iff and extension](Q1Grover/Swap/Feasibility.lean) decide feasibility even with time-dependent directed edges. [Minimality](Q1Grover/Swap/Minimal.lean) and [six-layer examples](Q1Grover/Swap/Boundary.lean) delimit the result. [Counting and cost tests](../result/2026-12-18-borrowed-swap/README.md) are separate. |

The [one-gate refinement](borrowed-surplus.md) studies how many blocks can
interact when the projected count is nearly tight. This follow-up is separate
from the frozen eight-entry audit. The [older eight-wire example](borrowed-residual.md)
has a one-column-set proof that eleven gates cannot suffice.

The separate [unrestricted-depth analysis](borrowed-many.md) studies repeated
copies of an arbitrary invertible matrix. It uses an [explicit thin matrix
rank bound](borrowed-thin-rank.md) and [counts of partially commuting gate
sequences](borrowed-counting.md). Its conclusions on typical matrices do not
settle whether adjoining identity wires can reduce the optimum of a given map.

The [audit record](../result/2026-12-18-borrowed-audit/README.md) identifies the
source snapshots and build targets. The proofs use Boolean
permutations. The extension to superpositions with a reference system uses
linearity and the absence of phases. The [small-width counts and amplitude
checks](../result/2026-12-18-borrowed-depth/README.md) and [schedule rewriter
tests](../result/2026-12-18-borrowed-cap/README.md) are independent evidence.

### Directed-path CNOT

The [alternative study](path-cx.md) restricts every gate to an adjacent
rightward edge. `Q1Grover.PathCX.Layout.Correct.low_right` proves that a cheap
crossing of one edge forces lower bounds on all earlier edges simultaneously.
See the [experiment record](../result/2026-12-18-path-cx/README.md),
[ordering corollaries](path-cx-order.md) and
[additional checks](../result/2026-12-18-path-cx-order/README.md).

### Evidence policy

1. **Identify the new step.** Write the complete argument. Cite established
   results at the point of use and check that their hypotheses hold. Select the
   theorem or essential lemma whose failure would invalidate the contribution.
2. **State the boundary.** Formalize the smallest model that expresses that
   step. Reuse checked lemmas where available. Express any external premise as
   a hypothesis and cite its justification. Never assume the proposed result,
   introduce a project axiom for it, or leave a `sorry`.
3. **Record the evidence.** Link the paper claim to the source file, fully
   qualified declaration, hypotheses, and conclusion. Include the revision,
   [build command](#build), and axiom audit for the cited result. State what
   remains conditional, what is proved on paper, and what is tested in code.

For example, a theorem about matching-layer depth in the pure CNOT model says
nothing by itself about physical elapsed time, another gate set, or a separately
implemented circuit beyond the stated model correspondence.

## From a research question to an experiment

When a question depends on a theoretical prediction, use the [experiment skill](../../.agents/skills/research-experiment/SKILL.md) to identify the smallest model that expresses it. Keep reusable abstractions here; cite the definition or theorem in the [experiment record](../result/template.md) and identify the output that tests its prediction. Empirical comparisons, reproductions, and exploratory measurements can start directly from a protocol. An observation on one instance is not a proof for all instances.

## Build

**2026-12-19 snapshot:** The [batched check of `BorrowedPair9`](../result/2026-12-18-borrowed-audit/README.md#分批核验进度)
was interrupted. The three original proof files remain in this snapshot. The
protected rebuild checks for their batched replacements and will stop until
they are verified and installed. Do not run the unpartitioned proofs. The
commands below describe the procedure after that step.

The [eight-entry audit and clean rebuild](../result/2026-12-18-borrowed-audit/README.md#从快照重建-lean)
use the frozen sources, the locked package cache and a fresh local build
directory. Start at the **repository root**. For a quick check of the current
source set, or to check an already built workspace, use:

```sh
v=apaper/code/borrowed_depth/verification
python3 -EB "$v/rebuild.py" plan
t=$(mktemp -d)
python3 -EB "$v/rebuild.py" workspace "$t/check"
```

`plan` needs only Python. `workspace` requires the compiled imports. For a
fresh build, follow the linked `clean` procedure, which builds one local
module at a time in import order. The [runner](../code/borrowed_depth/verification/limited.sh)
checks host and ancestor headroom and a user service with active cgroup limits.
It rejects overlap, missing limits and memory pressure. It limits the whole
process group to one CPU, no swap and at most 8 GiB. Never launch the old
unpartitioned nine-wire decision. Only the two approved batched sources pass
the [rebuild checks](../code/borrowed_depth/verification/rebuild.py).

The project pins Lean **4.31.0** and Mathlib **v4.31.0**. If the locked
third-party cache still needs to be fetched, or if the default foundation and
directed-path targets are needed separately, use a new directory per step
from `apaper/theory/` with [elan](https://github.com/leanprover/elan) available:

```sh
set -eu
t=$(mktemp -d)
guard=../code/borrowed_depth/verification/limited.sh
bash "$guard" "$t/cache" 3600 4096 lake exe cache get
bash "$guard" "$t/base" 3600 4096 lake build Q1Grover Q1GroverTest
```

The default imports of `Q1Grover` and `Q1GroverTest` are frozen with the
directed-path results. The [earlier four-entry build](../result/2026-12-18-borrowed-swap/README.md#重建四组证明)
is a historical subset of the eight explicit CNOT targets.
Warnings are treated as errors. The proofs contain no `sorry` or
project-defined axioms. The respective test modules and
[Axioms.lean](Q1GroverTest/Axioms.lean) check the recorded axiom lists for
the main results using `#guard_msgs`. These lists contain only `propext`,
`Classical.choice` and `Quot.sound`, or subsets thereof.

## Modules

| File | Content |
| --- | --- |
| [Q1Grover/BorrowedLayer.lean](Q1Grover/BorrowedLayer.lean) | Matching layers, Boolean action, involution and cancellation |
| [Q1Grover/BorrowedAmbient.lean](Q1Grover/BorrowedAmbient.lean) | Fixed data labels, borrowing on a separate register, gate budgets and moving a realization between register sizes |
| [Q1Grover/BorrowedCap.lean](Q1Grover/BorrowedCap.lean) | The exact gate threshold for each strict expansion of the four-layer class |
| [Q1GroverTest/Borrowed.lean](Q1GroverTest/Borrowed.lean) | Four-layer bounds and axiom audit; see the [declaration list](borrowed-normal-form.md#8-证明覆盖范围) |
| [Q1GroverTest/Minimum.lean](Q1GroverTest/Minimum.lean) | Minimum size at any deadline and checked finite coverage |
| [Q1GroverTest/Permutation.lean](Q1GroverTest/Permutation.lean) | Permutation lower bounds, constructions and exact depth |
| [Q1GroverTest/Swap.lean](Q1GroverTest/Swap.lean) | Deletion, directed feasibility, minimality and six-layer boundaries |
| [Q1GroverTest/DirectSum.lean](Q1GroverTest/DirectSum.lean) | Four-layer projection, identity pool, budgets and optimality |
| [Q1GroverTest/Penalty.lean](Q1GroverTest/Penalty.lean) | Five-layer endpoint lower bound and sharp gate difference for all copy counts |
| [Q1GroverTest/Tradeoff.lean](Q1GroverTest/Tradeoff.lean) | Small closed supports, batched exclusions and first gate savings |
| [Q1GroverTest/Projection.lean](Q1GroverTest/Projection.lean) | Projected row certificates, direct sums, full deadline formula and isolation |
| [Q1Grover/PathCX.lean](Q1Grover/PathCX.lean) | Directed-path gate lists, relay labels, lower bounds on cuts, and simultaneous domination by a center profile |
| [Q1Grover/PathCXConstruction.lean](Q1Grover/PathCXConstruction.lean) | Correctness and edge counts of both constructions, exact budget tests, and natural-valued edge prices |
| [Q1Grover/PathCXFrontier.lean](Q1Grover/PathCXFrontier.lean) | Exact Pareto profiles, with one distinct representative per adjacent zero/plus pair after deleting the borrowed relays |
| [Q1Grover/PathCXSupport.lean](Q1Grover/PathCXSupport.lean) | Equivalence of the label test to coefficient equality for all allowed inputs of a phase-free permutation |
| [Q1GroverTest/PathCX.lean](Q1GroverTest/PathCX.lean) | Two relay orderings, a broken borrowed-wire word, a `ZDP` Pareto example, and the conflicting edges and 13-gate optimum for `PPZZ` |
| [Q1GroverTest/Axioms.lean](Q1GroverTest/Axioms.lean) | Axiom audit enforced by `#guard_msgs` |

`Borrowed` and `PathCX` are standalone fixed-wire models. Several legacy Lean
modules from earlier full-application scoping remain under the historical namespace
for frozen build compatibility; they are outside the current component claims and
are not listed as evidence here.

## Scope relative to the circuit IR

The [implementation guide](../code/README.md) assigns resource accounting to
the project circuit IR. `Borrowed` measures full-connectivity CNOT matching depth
and counts CNOTs and borrowed wires; `PathCX` only permits rightward adjacent CNOTs.
The following lie outside these models:

- qubit `alloc`/`free` and ancilla lifetimes, and therefore width beyond the wire count;
- measurements and classically controlled corrections;
- non-CNOT gates, relative-phase substitutions and physical timing.

Extend the model only if the selected theorem needs an excluded effect.
If a claim concerns an exported circuit, document how it corresponds to the
checked object and which translation steps remain unverified.
