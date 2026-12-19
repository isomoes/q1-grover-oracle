# First-paper scope: the reversible component as the unit of study

## Decision summary (2026-12-18)

- **Adopted:** The first paper uses a reversible component as its unit of study.
  It abstracts a problem, states mathematical claims, and checks them independently
  with code and formal proof. The core conclusion must stand on the component boundary
  without relying on a larger application circuit.
- **Basis:** Resource metrics and implementation details for larger circuits change
  with other components and scheduling choices. A component-level claim can isolate a
  mathematical mechanism and be tested against a matching interface and cost model.
- **Open question:** The original decision left the specific component and metric to a
  candidate comparison. The same-day
  [component comparison](component-choice-2026-12-18.md) selects all-to-all CNOT
  circuits with strictly restored borrowed qubits.
- **Reconsideration condition:** Abandon a candidate if an equivalent theorem or
  construction under the same assumptions already covers it; widen the boundary only
  if the claimed phenomenon requires crossing components.

## How a component result stands independently

A useful component question has the form: **for which class of inputs, under what
interface and workspace constraints, can we prove a verifiable guarantee?** The paper
should separate three kinds of evidence:

- the mathematical statement, its assumptions, and a matching lower bound or optimality
  argument when an optimum is claimed;
- formal evidence for the new step that carries the contribution, with the remaining
  proof written out;
- independent implementation checks, small cases, and reproducible enumerations for
  the observed instances.

When comparing with prior work, record the closest result, its exact workspace and
input assumptions, and an instance that distinguishes the two. State what would
falsify a candidate; do not treat a finite search or a more elaborate construction as
proof of novelty alone.

## Next steps

The component selection, seven-candidate comparison, and first set of exact results
are in the [component comparison](component-choice-2026-12-18.md). Formal obligations
and evidence use the [formal verification policy](formal-verification-2026-12-18.md)
and the [research plan](../../docs/research-plan.md#component-study). The directed-path
CNOT study is retained as a separate alternative; the two are not merged into one
paper.
