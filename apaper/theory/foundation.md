# Legacy foundations (outside current scope)

This file formerly documented an earlier, broader software-verification foundation
for full-circuit counting and transcript interfaces. That material is no longer part
of the active project claims and its detailed content has been removed.

The current first-paper scope is the standalone reversible component described in
[the component scope decision](../synthesis/first-paper-scope-2026-12-18.md) and
[component comparison](../synthesis/component-choice-2026-12-18.md): all-to-all CNOT
circuits with strictly restored borrowed qubits. See the
[theory evidence map](README.md) for the active definitions, theorems and Lean
declarations, and [path-cx.md](path-cx.md) for the separate directed-path alternative.

A few legacy Lean files remain in the repository under the historical `Q1Grover`
namespace so that frozen build manifests, import targets and verification records
continue to reproduce unchanged. They are retained for build compatibility only and
are not used as evidence for the current component claims.
