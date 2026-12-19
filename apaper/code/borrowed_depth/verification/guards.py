"""Emit the axiom queries and regression tests for the new proof families.

Run from the repository root. The query phase needs no Lean environment.
After compiling the imports, run the emitted queries through Lean, then
pass the saved output as the second argument to obtain guarded queries.
Only the four previously audited axiom lists are accepted.
"""

from pathlib import Path
import sys


THEORY = Path("apaper/theory")
IMPORTS = {
    "DirectSum": ("DirectSum.Batch", "DirectSum.Short"),
    "Penalty": ("Penalty.Sharpness",),
    "Tradeoff": ("Tradeoff.First", "Tradeoff.Tight.Equality"),
    "Projection": ("Projection.Rigidity",),
}
CLAIMS = (
    "depends on axioms: [propext, Classical.choice, Quot.sound]",
    "depends on axioms: [propext, Quot.sound]",
    "depends on axioms: [propext]",
    "does not depend on any axioms",
)


def require(test, message):
    if not test:
        raise ValueError(message)


def declarations(family):
    """Read public theorem names in these project files' declaration style."""
    found = {}
    for path in sorted((THEORY / "Q1Grover" / family).rglob("*.lean")):
        stack = []
        for line in path.read_text().splitlines():
            if line.startswith("namespace "):
                stack.append(line.split()[1])
            elif line.startswith("end "):
                require(stack and line.split()[1] == stack.pop(), (path, line))
            elif line.startswith("theorem "):
                name = ".".join([*stack, line.split()[1]])
                require(name not in found, name)
                found[name] = path
        require(not stack, (path, stack))
    require(found, family)
    return found


def render(family, log=None):
    names = declarations(family)
    for target in IMPORTS[family]:
        yield f"import Q1Grover.{target}"
    lines = () if log is None else log.read_text().splitlines()
    if log is not None:
        require(len(lines) == len(names), (log, len(lines), len(names)))
    previous = None
    for i, (name, path) in enumerate(names.items()):
        if log is not None:
            yield ""
            if path != previous:
                previous = path
                yield "-- " + str(path.relative_to(THEORY / "Q1Grover"))
            entry = lines[i]
            prefix = f"'{name}' "
            require(entry.startswith(prefix) and entry[len(prefix) :] in CLAIMS, entry)
            yield f"/-- info: {entry} -/"
            yield "#guard_msgs in"
        yield f"#print axioms {name}"


if __name__ == "__main__":
    if len(sys.argv) not in (2, 3) or sys.argv[1] not in IMPORTS:
        raise SystemExit("guards.py " + "|".join(IMPORTS) + " [query.log]")
    print(
        "\n".join(
            render(sys.argv[1], None if len(sys.argv) == 2 else Path(sys.argv[2]))
        )
    )
