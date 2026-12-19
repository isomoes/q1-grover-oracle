"""Generate bounded kernel checks for the original pure-register thresholds."""

from contextlib import redirect_stdout
from io import StringIO
import sys

from boundary import build
from emit_profile import ints
from prefix import target
from width import require


def chunks(bins):
    start = weight = 0
    for i, (front, pairs) in enumerate(bins):
        delta = 2 * front + pairs
        require(delta <= 120, delta)
        if weight + delta > 120 or i - start == 24:
            yield start, i - start
            start = i
            weight = 0
        weight += delta
    yield start, len(bins) - start


def emit(n, probe):
    trial = target(n)
    count = len(trial["bins"])
    batches = list(chunks(trial["bins"]))
    text = StringIO()
    with redirect_stdout(text):
        build(n)
    old = text.getvalue()
    old = old.replace(
        "import Q1Grover.Tradeoff.Middle", "import Q1Grover.Tradeoff.Prefix"
    )
    old = old.replace("boundary.py ", "emit_prefix.py ")
    old = old.replace(
        "set_option maxHeartbeats",
        "set_option Elab.async false\nset_option maxHeartbeats",
    )
    cost = 7 + n
    before, after = old.split(
        f"theorem all_pairs : dispatch left4 allowed (accepts 0 {cost} target) = true := by\n"
        "  decide +kernel"
    )
    if probe:
        before = before.split("theorem filters")[0]
    print(before, end="")
    for var, key in (("heads", "xs"), ("later", "ys"), ("visit", "zs")):
        print(f"private def {var} : List (Fin {n}) := {ints(trial[key])}")
    print(f"""
private def starts := Prefix.first left4 heads later
private def accept := Prefix.test left4 allowed later visit (accepts 0 {cost} target)

private theorem size : starts.length = {count} := by decide +kernel
""")
    for i, k in batches:
        print(
            f"private theorem b{i:03} : Intervals.part starts accept {i} {k} = true := by"
        )
        print("  decide +kernel")
        if probe:
            print(f"\nend Q1Grover.Borrowed.Tradeoff.Boundary{n}")
            return
    print("\ntheorem all_pairs : starts.all accept = true := by")
    print("  have h := Intervals.finish size accept")
    for i, _ in reversed(batches):
        print(f"  have h := Intervals.join b{i:03} h")
    after = after.replace(
        "  cost_bound model", "  Prefix.cost_bound (depth := 0) model"
    )
    after = after.replace(
        "filters pairs all_pairs",
        "filters pairs\n    (xs := heads) (ys := later) (zs := visit)\n"
        "    (by decide +kernel) (by decide +kernel) all_pairs",
    )
    print("  exact h" + after, end="")


if __name__ == "__main__":
    require(sys.argv[1] in ("8", "9") and sys.argv[2:] in ([], ["probe"]), "usage")
    emit(int(sys.argv[1]), sys.argv[2:] == ["probe"])
