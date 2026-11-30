"""Emit a Lean-checkable upper-bound certificate for the paper's 93-site witness.

All scientific claims are checked in Witness93.lean. A faulty table or a faulty
parse emitted here cannot discharge its bounds or target proof in Lean.
"""
from pathlib import Path

frames = [
    ("AACACC", "C", "CUUGUGAGAGGUU"),
    ("CCCACC", "C", "CUUGUGAGAGGGG"),
    ("UGGAGG", "G", "GUUCUCACACCCA"),
]
h, t = 4, 1
arm = "(" * h + "." * t + ")." * (h - 1) + ")"
branch = "(((.((" + arm + "(..)(.)).))))"
shape = branch * 3
word = "".join(u + "A"*h + d*t + ("U"+d)*(h-1) + "U" + v for u,d,v in frames)
n = len(word)
assert n == len(shape) == 93
B = n + 1
partner = dict(zip("ACUG", "UGAC"))
values = [[0] * (n-i+1) for i in range(n+1)]
for i in reversed(range(n)):
    for length in range(1, n-i+1):
        end = i + length
        best = (shape[i] != ".") + values[i+1][length-1]
        for j in range(i+1, end):
            if word[i] == partner[word[j]]:
                best = max(best, B + (shape[i] != "(") + values[i+1][j-i-1]
                           + (shape[j] != ")") + values[j+1][end-j-1])
        values[i][length] = best

tokens = {".":"dot", "(":"op", ")":"cl"}
def array(entries):
    return "#[" + ",".join(map(str, entries)) + "]"

def target_term(lo, hi):
    if lo == hi:
        return ".empty"
    if shape[lo] == ".":
        return f"(.skip _ {target_term(lo+1,hi)})"
    depth = 1
    j = lo+1
    while depth:
        depth += int(shape[j] == "(") - int(shape[j] == ")")
        j += 1
    return f"(.pair _ _ rfl {target_term(lo+1,j-1)} {target_term(j,hi)})"

out = [
    "import IntervalCertificate", "namespace RNA.Witness93",
    "open RNA.Folding RNA.Certificate", "set_option maxHeartbeats 0",
    "set_option maxRecDepth 32768",
    "/-- The explicit clause word and its target in printed branch order. -/",
    "def sites : Array Site := " + array(f"(.{a},.{tokens[b]})" for a,b in zip(word,shape)),
    "def site (i : Nat) := sites[i]?.getD (.A,.dot)",
]
for i,row in enumerate(values):
    out.append(f"def row{i} : Array Nat := " + array(row))
out += [
    "def table := " + array(f"row{i}" for i in range(n+1)),
    "def value (i n : Nat) : Nat := ((table[i]?.getD #[])[n]?).getD 0",
    f"def word := span site 0 {n}",
    f"theorem target : Fold word (word.map Prod.snd) {shape.count('(')} 0 := by",
    "  exact " + target_term(0,n),
]
# Keep each proof a separate declaration, to bound the checker's working set.
for i in range(n):
    out += [f"private theorem checked{i} : rowOK 93 94 site value {i} = true := by decide"]
out += [
    "theorem checked (i : Nat) (hi : i < 93) : rowOK 93 94 site value i = true := by",
]
# Split the index by a balanced decision tree. Each leaf uses the checked proof.
def emit_cases(lo,hi,ws):
    if hi-lo == 1:
        out.append(ws + f"exact (show i = {lo} by omega) ▸ checked{lo}")
        return
    m = (lo+hi)//2
    out.append(ws + f"by_cases bound{m} : i < {m}")
    for a,b in ((lo,m),(m,hi)):
        out.append(ws + "·")
        emit_cases(a,b,ws+"  ")
emit_cases(0,n,"  ")
out += [
    "/-- Every distinct compatible rival has at most 32 pairs. -/",
    "theorem witness_unique : Fold word (word.map Prod.snd) 33 0 ∧",
    "    ∀ ts k d, Fold word ts k d → ts ≠ word.map Prod.snd → k < 33 := by",
    "  refine ⟨target, ?_⟩", "  intro ts k d rival diff",
    "  have h := bound checked rival 0 93 (by decide) rfl",
    "  have top : value 0 93 = 33*94 := by decide",
    "  rw [top] at h",
    "  have hd : d ≠ 0 := fun e => diff (trace_of_zero rival e)",
    "  omega", "end RNA.Witness93", "#print axioms RNA.Witness93.witness_unique",
]
Path(__file__).with_name("Witness93.lean").write_text("\n".join(out)+"\n")
