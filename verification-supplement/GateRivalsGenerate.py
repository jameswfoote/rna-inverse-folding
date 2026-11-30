"""Build Lean rival trees from proposed additions. Lean rechecks every resulting tree."""
from pathlib import Path
import json

ROOT = Path(__file__).resolve().parent
ADDITIONS = ROOT / "rivals.json"
OUT = ROOT / "GateRivalData.lean"
ARM = "(" * 4 + "." + ")." * 3 + ")"
SHAPE = ("(((.((" + ARM + "(..)(.)).))))") * 3


def partners(shape):
    stack, result = [], []
    for i, token in enumerate(shape):
        if token == "(":
            stack.append(i)
        elif token == ")":
            result.append((stack.pop(), i))
    if stack:
        raise ValueError("Unbalanced target")
    return result


def conflict(a, b):
    i, j = a
    k, l = b
    return len({i, j, k, l}) < 4 or i < k < j < l or k < i < l < j


def tree(edges):
    forward = dict(edges)
    def go(i, end):
        if i == end:
            return "z"
        if i not in forward:
            return "(u " + go(i+1, end) + ")"
        j = forward[i]
        if not i < j < end:
            raise ValueError("Bad pairing")
        return "(p " + go(i+1, j) + " " + go(j+1, end) + ")"
    return go(0, len(SHAPE))


def main():
    cuts = json.loads(ADDITIONS.read_text())
    target = partners(SHAPE)
    assert len(cuts) == 1212 and len(SHAPE) == 93 and len(target) == 33
    if len({tuple(map(tuple,c)) for c in cuts}) != len(cuts):
        raise ValueError("Duplicate records")
    output = [
        "import GateRivals", "import Witness93", "namespace RNA.GateRivalData",
        "open RNA.GateRivals RNA.GeometryBridge RNA.Folding",
        "set_option maxRecDepth 32768", "set_option maxHeartbeats 0",
        "private abbrev p := Tree.pair", "private abbrev u := Tree.skip",
        "private abbrev z := Tree.empty",
        "def targetTree : Tree := " + tree(target),
        "def targetTags := targetTree.tags",
        "def targetMate : Array Nat := #[" + ",".join(str(dict(target).get(i, 93)) for i in range(93)) + "]",
        "def targetArc (a b : Nat) : Bool := decide (b < 93) && (targetMate[a]?.getD 93 == b)",
        "theorem target_tags_agree : targetTags = RNA.Witness93.word.map Prod.snd := by decide",
        "theorem target_score : targetTree.score = 33 := by decide",
        "abbrev Record := List Arc × Tree",
        "def good (r : Record) : Bool := check 93 33 targetTags targetArc r.1 r.2",
    ]
    for i, cut in enumerate(cuts):
        added = [tuple(e) for e in cut]
        keep = [e for e in target if all(not conflict(e, a) for a in added)]
        arcs = ",".join(f"({a},{b})" for a, b in added)
        output.append(f"def r{i:04d} : Record := ([{arcs}],{tree(keep+added)})")
    chunk = 16
    groups = []
    for i in range(0, len(cuts), chunk):
        name = f"g{i//chunk:03d}"
        groups.append(name)
        output.append(f"def {name} : List Record := [" + ",".join(f"r{j:04d}" for j in range(i,min(i+chunk,len(cuts)))) + "]")
        output.append(f"theorem ok_{name} : {name}.all good = true := by decide")
    output += [
        "def groups : List (List Record) := [" + ",".join(groups) + "]",
        "def records := groups.flatten",
        "/-- The additions have the same stable zero-based order as rivals.json. -/",
        "def cuts := records.map Prod.fst",
        "theorem all_groups : groups.all (fun g => g.all good) = true := by",
        "  simp only [groups,List.all_cons,List.all_nil," + ",".join("ok_"+g for g in groups) + "]",
        "  decide",
        "theorem cut_excludes_design {added : List Arc} (member : added ∈ cuts) (word : Nat → Site)",
        "    (targetOK : ∀ {a b}, targetArc a b = true → (word a).1 = complement (word b).1)",
        "    (extraOK : ∀ {a b}, (a,b) ∈ added → (word a).1 = complement (word b).1) :",
        "    ¬ PhysicalDesign word 0 93 33 (RNA.Witness93.word.map Prod.snd) := by",
        "  obtain ⟨r,hr,ha⟩ := List.mem_map.mp member",
        "  obtain ⟨g,hg,hin⟩ := List.mem_flatten.mp hr",
        "  have pass := List.all_eq_true.mp (List.all_eq_true.mp all_groups g hg) r hin",
        "  rw [←target_tags_agree]",
        "  exact check_excludes_design 93 33 targetTags targetArc r.1 r.2 pass word targetOK",
        "    (fun h => extraOK (ha ▸ h))",
        "end RNA.GateRivalData",
        "#print axioms RNA.GateRivalData.cut_excludes_design",
    ]
    OUT.write_text("\n".join(output)+"\n")

if __name__ == "__main__":
    main()
