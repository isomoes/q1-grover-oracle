# How formal verification supports the core contribution

## Decision summary (2026-12-18)

- **Adopted:** The project uses selective formal verification. The paper gives the
  complete argument; Lean 4 checks the new theorem, its essential lemmas, and any new
  step needed to apply an established result.
- **Basis:** A claim about a component is only as strong as its central new inference.
  The key question is which step is not already supplied by cited prior work.
- **Open obligation:** For each core claim, name that step precisely and link the
  checked declaration, hypotheses, build record and any remaining written argument.
- **Reconsideration condition:** If an assumption of a cited result changes, a necessary
  step is missing or disputed, or the innovation itself relies on that step, revisit the
  affected inference and either prove it or narrow the claim.

## How the proof boundary is drawn

Suppose the literature proves: for every object satisfying condition $P$, property $Q$
holds. We propose an object $A$ whose novelty lies in proving $P(A)$.

1. **Cite the established result.** Give the source and exact theorem, and check that
   its hypotheses have the same meaning here.
2. **Prove the new step.** Make $P(A)$ the Lean proof target. Assuming $P(A)$ and only
   deriving $Q(A)$ does not establish the new contribution.
3. **State the evidence scope.** Explain how the paper derives $Q(A)$ from the checked
   declarations. If a program implements $A$, provide separate evidence for the
   correspondence between code and the model; executable data support only the tested
   conditions.

Reproving standard mathematics, rechecking every cited component, or formalizing an
entire application is outside the default scope. Existing checked results remain
available as reusable background, with their coverage and limits listed in the
[theory directory](../theory/README.md#modules).

## Current proof targets

After the [component selection](component-choice-2026-12-18.md), the key new inference
is the extraction of necessary relay structure from an arbitrary four-layer matching,
the proof that exterior-wire counts remain necessary inside larger circuits, and the
endpoint-count/local-move bounds that determine each threshold. See the
[four-layer proof checklist](../theory/borrowed-normal-form.md#8-证明覆盖范围),
[exact width](../theory/borrowed-width.md),
[gate-cap criterion](../theory/borrowed-budgets.md#5-证明与实现定位),
[independent audit targets](../theory/Q1GroverTest/Borrowed.lean) and
[clean rebuild record](../result/2026-12-18-borrowed-audit/README.md). The separate
directed-path alternative has its own declaration list in
[path-cx.md](../theory/path-cx.md#7-已核验的命题).

**2026-12-19 additions:** Three independent entries check the minimum-size exclusion
for arbitrary borrowed width ([Minimum](../theory/Q1GroverTest/Minimum.lean)), the
permutation depth classification
([Permutation](../theory/Q1GroverTest/Permutation.lean)), and alternating three-gate
deletion plus directed feasibility
([Swap](../theory/Q1GroverTest/Swap.lean)). The
[four-entry rebuild](../result/2026-12-18-borrowed-swap/README.md#形式证明) reports
192 local modules and axiom assertions for 415 distinct declarations. Minimal-subtable
counts and weighted choice values have separate written and program checks.
