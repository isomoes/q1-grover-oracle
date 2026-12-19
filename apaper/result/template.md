# Experiment record

Copy this file to a named experiment directory when beginning an experiment. Keep
the fields relevant to the question; this template is not a result.

For the current standalone component, record the fixed wire-label interface, the
borrowed-wire initial/final-state contract, the matching-layer rule, and the exact
requested observable. Omit fields that do not apply to the chosen experiment.

## Theory model (only for a model-driven question; otherwise omit)

- Concrete question → abstract statement (theory note and locator, if available):
- Established results used (source, locator, applicable hypotheses); assumptions and excluded effects:
- New mathematical step and written argument, if any (claim and locator):
- [Formal evidence](../theory/README.md#proof-evidence), if used: exact Lean declaration, revision, check command/result, hypotheses and remaining obligations:
- Small instance or boundary case; what is proved versus predicted:
- Model input → test input; invariant → validity check; observable → output field:
- Competing prediction or counterexample the measurement could distinguish:

## Protocol (record before running)

- Originating question or synthesis decision:
- Experiment entry point (repository-relative path under `apaper/code/`):
- Cases and selection rationale; baseline and fixed conditions if comparing:
- Primary observable, units, and validity control:
- Instances/seeds, budget, and stopping rule; threshold or tolerance if testing a claim:
- Dated amendments after observing data (if any):

| Field | Value |
|---|---|
| Experiment ID / date | Pending |
| Research question or hypothesis | Pending |
| Component / family, instance parameters and variant | Pending |
| Legal inputs, outputs, preserved registers and phase convention | Pending |
| Borrowed wires: required initial and final states | Pending |
| Wire labels and ordering conventions | Pending |
| Baseline source / version / statement | Pending |
| Implementation revision / dependency lock / environment | Pending |
| Toolchain / simulator versions | Pending |
| Gate set, layer convention, connectivity and scheduling model | Pending |
| Resource-accounting implementation and counting rules | Pending |
| Reproduction and verification commands, including working directory | Pending |

## Correctness evidence

If citing a model theorem, state how the implementation corresponds to the model and
what is checked independently. Limit any claim of formal verification to the checked
statement.

Record exhaustive component checks, phase-sensitive amplitude checks on small
instances where applicable, workspace restoration, and independent replay or
certificate checks. State what is simulated, symbolically checked, or justified
mathematically.

## Resource table

| Component instance / variant | Data wires n | Borrowed wires b | Matching depth d | Total CNOTs g | Other gates | Notes / bound |
|---|---:|---:|---:|---:|---|---|
| Pending | Pending | Pending | Pending | Pending | Pending | Pending |

Record counts by gate family when multiple gate kinds occur. For lower-bound
certificates, report the model parameters and the relevant per-wire or per-block
quantities. Link raw outputs and document differences from any baseline.

## Interpretation

For exploration, report the pattern and exceptions within the sampled cases. For
comparison or reproduction, report the difference from the baseline or reference. For
a model test, compare with the prediction under its assumptions. Separate explanations
suggested after the run from claims the run actually tested.

Link each attempt's command, exit status, and raw output; identify the calculation
behind the reported comparison. State whether the protocol was completed, blocked, or
invalid before interpreting the hypothesis.

State the supported conclusion, uncertainty, failed variants, and remaining checks.
Distinguish literature-reported counts from measurements made here.
