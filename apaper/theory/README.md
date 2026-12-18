# Theory

This directory holds mathematical models, written arguments, and Lean 4 proofs.
Under the [project policy](../../docs/research-plan.md#formal-verification-scope),
formal verification supplies evidence for the central new mathematical steps.
The [existing foundations](foundation.md) document reusable results and their limits.

## Proof evidence

For the [first paper](../../docs/research-plan.md#component-study), start with the
component specification, a proposed claim, and a boundary case. The specific
proof target depends on the component selected.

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

For example, `Q1Grover.CircuitOracle.count_circuit` proves an identity for
gate-family counts on a fixed gate list. Its hypotheses and conclusion say
nothing about elapsed time or the behavior of a separate implementation.

## From a research question to an experiment

When a question depends on a theoretical prediction, use the [experiment skill](../../.agents/skills/research-experiment/SKILL.md) to identify the smallest model that expresses it. Keep reusable abstractions here; cite the definition or theorem in the [experiment record](../result/template.md) and identify the output that tests its prediction. Empirical comparisons, reproductions, and exploratory measurements can start directly from a protocol. An observation on one instance is not a proof for all instances.

## Build

With [elan](https://github.com/leanprover/elan) available, run from this directory:

```sh
lake exe cache get   # first time: fetch prebuilt Mathlib
lake build
```

The project pins Lean **4.31.0** and Mathlib **v4.31.0**. The existing library
uses `Finset` and `Fintype` to count marked keys.

The default build covers the library `Q1Grover` and the test library `Q1GroverTest`.
Warnings are treated as errors. The proofs contain no `sorry` or project-defined axioms.
`Q1GroverTest/Axioms.lean` checks during the build that the main results depend only on
Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`); a new axiom
dependency breaks the build.

## Modules

| File | Content |
| --- | --- |
| [Q1Grover/Model.lean](Q1Grover/Model.lean) | Block-cipher interface, transcript predicate, secret acceptance, transcript extension, `Q1Data.ofCollect`, marked-key set $\mathcal M_T$ and count $M$, and uniqueness ⇔ $M=1$ |
| [Q1Grover/Oracle.lean](Q1Grover/Oracle.lean) | Signed-basis semantics, abstract reversible computation, and the abstract compute–mark–uncompute contract `PredicateComputation` |
| [Q1Grover/Circuit.lean](Q1Grover/Circuit.lean) | NCT+`Z` gate syntax on `BitVec n`, its semantics, inverse, gate-family counts, and the implementation contract `CircuitOracle` |
| [Q1Grover/AES128.lean](Q1Grover/AES128.lean) | 128-bit key/block types, $N=2^{128}$, bounds on $M$, and the AES-sized `Implementation` contract |
| [Q1GroverTest/Examples.lean](Q1GroverTest/Examples.lean) | Toy transcript ambiguity, relative signs, abstract cleanup, and a witness that the abstract contract is permissive |
| [Q1GroverTest/Circuit.lean](Q1GroverTest/Circuit.lean) | A gate-level oracle with intermediate garbage: cleanup, signs, and gate counts |
| [Q1GroverTest/Axioms.lean](Q1GroverTest/Axioms.lean) | Axiom audit enforced by `#guard_msgs` |

The library has two layers:

- **`PredicateComputation`** (abstract). It states the semantic shape of
  compute–mark–uncompute, and `clean_oracle` follows from the inverse law. It doesn't
  constrain implementations: `flag` may evaluate the predicate itself
  (`Examples.abstract_contract_permissive`).
- **`CircuitOracle`** (implementation contract). Its conclusions require a proof
  of `computes` for the chosen gate list. The mark is a single `Z` on one wire.
  `CircuitOracle.clean_oracle` proves full key and workspace restoration with sign
  $b\mapsto b\oplus f_T(K)$. `CircuitOracle.count_circuit` proves
  $C_g(O_T)=2C_g(U)+[g=Z]$ for each gate family $g$. Both refer to the same gate list.
  `Circuit.toReversible` connects the circuit layer to the abstract one.

`AES128.CipherModel` is an abstract interface. The library does not establish
conformance of a concrete AES implementation or prove Grover's success formula.
Neither is a prerequisite for a standalone component result.

## Scope relative to the circuit IR

The [implementation guide](../code/README.md) assigns resource accounting to
the project circuit IR. The Lean gate layer covers fixed wires, NCT and `Z`
gates only. The following lie outside its semantics:

- qubit `alloc`/`free` and ancilla lifetimes, and therefore width beyond the wire count;
- measurements and classically controlled corrections, such as measurement-based
  uncomputation of temporary ANDs;
- relative-phase gate substitutions, T gates, and depth or scheduling.

Extend the model only if the selected theorem needs an excluded effect.
If a claim concerns an exported circuit, document how it corresponds to the
checked object and which translation steps remain unverified.

## Reference conventions for the later application

- **Bit order.** Wire `i` is bit `i` of `BitVec n` (`getLsbD i`). Key wires are
  `0…127` and workspace wires follow (`cleanInput`). Fix the FIPS 197 byte → state →
  bit map once, record it here, and match the IR's ordering (see the [implementation guide](../code/README.md)).
  A mismatch here is the most likely source of a silent error.
- **Known-answer tests.** `decide` on 128-bit values over ten rounds is likely too slow
  in the kernel. Prefer `bv_decide`, or `rfl`/`decide` on definitions that reduce through
  `Nat` arithmetic. `native_decide` adds the `Lean.ofReduceBool` axiom. If it is used,
  confine it to the test library and update the axiom audit and this README.

The earlier roadmap for a complete AES definition, full circuit conformance,
complex-state semantics, and rederivation of standard Grover results is deferred.
Reopen only the part needed to justify a new claim or resolve a specific gap.
