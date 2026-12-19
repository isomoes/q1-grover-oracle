"""Produce a negative control for the interval combinator of each certificate.

The missing interval contains a failing test, so reducing closed propositions
cannot accidentally close the gap. No expensive matrix search is performed.
"""

import sys

from batches import SPLIT, check


def omit(name):
    total, width = {
        "BorrowedProfile12": (34, 4),
        "BorrowedProfile15": (82, 2),
        "BorrowedPair9": (284, 4),
    }[name]
    print("import Q1Grover.BorrowedProbeBlock")
    print("set_option Elab.async false")
    print("set_option maxRecDepth", 8192 if name == "BorrowedPair9" else 4096)
    print("namespace Omission")
    print(SPLIT)
    print(f"private def front := List.range {total}")
    print(f"private def valid (i : Nat) := i != {width}")
    code = check(
        "front",
        "valid",
        total,
        width,
        "b",
        "theorem incomplete : front.all valid = true",
        False,
    )
    skip = f"b{width:03}"
    print(
        code.replace(
            f"private theorem {skip} : part front valid {width} {width} = true := by\n"
            "  decide +kernel\n",
            "",
        ).replace(f"  have h := attach {skip} h\n", "")
    )
    print("end Omission")


if __name__ == "__main__":
    omit(sys.argv[1])
