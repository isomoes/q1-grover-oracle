"""Split three historical kernel reductions; preserve inputs and public types.

Run at the repository root. Only data from the pinned original is read;
the derived Lean source is written to stdout, never executed here.
"""

from hashlib import sha256
from pathlib import Path
import sys
import tarfile


BASE = Path("apaper/result/2026-12-18-borrowed-audit/lean-source.tar.gz")
OLD = {
    "BorrowedProfile12": "9e8d3c250c95d819fee3e1e12667a047260331204e8b999ed4ac028099075d8c",
    "BorrowedProfile15": "449cb84a0fd673d51b6a1054eea81219369bb52055d3b4ff344690b993dc6381",
    "BorrowedPair9": "1858edf1bab85241079780bbb72f2fb8ae93a6e982f3b3ead6a69e27d35b4214",
}

# Self-contained so the original 154-module import graph remains unchanged.
SPLIT = """
-- Bounded checks from verification/batches.py. The length and every
-- consecutive interval are proved inside the kernel.
private def part {α : Type} (xs : List α) (f : α → Bool) (i k : Nat) :=
  ((xs.drop i).take k).all f

private theorem attach {α : Type} {xs : List α} {f : α → Bool} {i k : Nat}
    (h : part xs f i k = true) (r : (xs.drop (i+k)).all f = true) :
    (xs.drop i).all f = true := by
  rw [← List.drop_drop] at r
  have both : (((xs.drop i).take k) ++ (xs.drop i).drop k).all f = true := by
    rw [List.all_append, Bool.and_eq_true]
    exact ⟨h,r⟩
  rwa [List.take_append_drop] at both

private theorem stopAt {α : Type} {xs : List α} {n : Nat}
    (h : xs.length = n) (f : α → Bool) : (xs.drop n).all f = true := by
  rw [List.drop_eq_nil_of_le h.le]
  rfl
"""

# Fold the checks before specializing the finite domains. Unifying a large
# closed `cert.filters` with an `&&` expression can start reducing the tests.
JOIN = """
private theorem threeRounds {n k : Nat} {b : Board n} (c : Certificate b k)
    (u v p q x y : Domains n)
    (changes : c.changes = [(u,v),(p,q)]) (hu : c.u = x) (hv : c.v = y)
    (a₁ : check b initial initial u v = true)
    (a₂ : check b u v p q = true) (a₃ : check b p q x y = true) :
    c.filters = true := by
  rw [Certificate.filters, changes, hu, hv, rounds, Bool.and_eq_true, rounds,
    Bool.and_eq_true, rounds]
  exact ⟨a₁,a₂,a₃⟩
"""
CONCLUSION = """ : cert.filters = true :=
  threeRounds cert left1 right1 left2 right2 left3 right3 rfl rfl rfl phase1 phase2 phase3
"""


def join_control(name):
    if name not in ("BorrowedProfile12", "BorrowedProfile15"):
        raise ValueError(name)
    text = split(name, original(name)).decode()
    # Same closed table and application as the full proof. The three premises
    # are local binders, so checking it does not redo the certificate reductions.
    start = text.split(SPLIT)[0]
    premises = """
example
    (phase1 : check (finish matrix inverseTranspose) initial initial left1 right1 = true)
    (phase2 : check (finish matrix inverseTranspose) left1 right1 left2 right2 = true)
    (phase3 : check (finish matrix inverseTranspose) left2 right2 left3 right3 = true)"""
    end = "\nend Q1Grover.Borrowed." + name.removeprefix("Borrowed") + "\n"
    return (start + JOIN + premises + CONCLUSION + end).encode()


def check(xs, f, total, width, name, theorem, probe):
    cuts = list(range(0, total, width))
    lines = [
        f"\nprivate theorem {name}Size : {xs}.length = {total} := by decide +kernel"
    ]
    for i in cuts[:1] if probe else cuts:
        lines.extend(
            [
                f"private theorem {name}{i:03} : part {xs} {f} {i} {min(width, total - i)} = true := by",
                "  decide +kernel",
            ]
        )
    if not probe:
        lines.extend([f"\n{theorem} := by", f"  have h := stopAt {name}Size {f}"])
        lines.extend(f"  have h := attach {name}{i:03} h" for i in reversed(cuts))
        lines.append("  exact h")
    return "\n".join(lines) + "\n"


def profile(n, probe):
    code = f"""
private def site (i : Fin {n}) := (initial i).all fun a => (initial i).all fun b =>
  ((left1 i).contains a && (right1 i).contains b) ||
    !pair (finish matrix inverseTranspose) initial initial i a b
"""
    code += check(
        f"(sites (n := {n}))",
        "site",
        n,
        1,
        "f",
        "private theorem phase1 : check (finish matrix inverseTranspose) initial initial left1 right1 = true",
        probe,
    )
    code += """
private theorem phase2 : check (finish matrix inverseTranspose) left1 right1 left2 right2 = true :=
  by decide +kernel
private theorem phase3 : check (finish matrix inverseTranspose) left2 right2 left3 right3 = true :=
  by decide +kernel
"""
    if not probe:
        code += JOIN + "\ntheorem filter_ok" + CONCLUSION
    code += f"""
private def front := grow left3 sites
private def valid (x : Profile {n}) := (grow right3 sites).all
  (Probe.unique cert.depth (finish matrix inverseTranspose) cert.first cert.last x)
"""
    total, width = {12: (34, 4), 15: (82, 2)}[n]
    return code + check(
        "front",
        "valid",
        total,
        width,
        "b",
        "theorem outer_ok : cert.outerCheck = true",
        probe,
    )


def split(name, data, probe=False):
    if name not in OLD or sha256(data).hexdigest() != OLD[name]:
        raise ValueError(("unrecognized baseline", name))
    text = data.decode().replace(
        "set_option maxHeartbeats",
        "set_option Elab.async false\nset_option maxHeartbeats",
    )
    if name == "BorrowedPair9":
        a, b = text.split(
            "theorem all_pairs : dispatch left5 allowed (paths.accept target) = true := by\n"
            "  decide +kernel\n"
        )
        code = """
private def front := grow left5 sites
private def valid (x : Profile 9) :=
  (grow (successors allowed x) sites).all (paths.accept target x)
"""
        code += check(
            "front",
            "valid",
            284,
            4,
            "b",
            "theorem all_pairs : dispatch left5 allowed (paths.accept target) = true",
            probe,
        )
    else:
        a, b = text.split(
            "theorem filter_ok : cert.filters = true := by decide +kernel\n"
            "theorem outer_ok : cert.outerCheck = true := by decide +kernel\n"
        )
        code = profile(int(name.removeprefix("BorrowedProfile")), probe)
    if probe:
        b = "\nend Q1Grover.Borrowed." + name.removeprefix("Borrowed") + "\n"
    return (a + SPLIT + code + b).encode()


def original(name):
    if name not in OLD:
        raise ValueError(name)
    with tarfile.open(BASE) as pack:
        return pack.extractfile(f"apaper/theory/Q1Grover/{name}.lean").read()


if __name__ == "__main__":
    if len(sys.argv) < 2 or sys.argv[2:] not in ([], ["probe"], ["join"]):
        raise SystemExit("batches.py Borrowed{Profile12|Profile15|Pair9} [probe|join]")
    item = sys.argv[1]
    if sys.argv[2:] == ["join"]:
        sys.stdout.buffer.write(join_control(item))
    else:
        sys.stdout.buffer.write(split(item, original(item), len(sys.argv) > 2))
