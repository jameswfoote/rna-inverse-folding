"""Materialize the fixed gate and ordered replacement groups as Lean literals."""
import json
from pathlib import Path
def make(root):
    cuts = json.loads((root / "rivals.json").read_text())
    arm = "("*4 + "." + ")."*3 + ")"
    target = ("(((.((" + arm + "(..)(.)).))))")*3
    pairs, stack = [], []
    for i,c in enumerate(target):
        if c == "(": stack.append(i)
        if c == ")": pairs.append((stack.pop(),i))
    def listing(group):
        if any(not 0 <= i < j < 93 for i,j in group): raise ValueError(group)
        return "[" + ",".join(f"({i},{j})" for i,j in group) + "]"
    assert len(pairs)==33 and len(cuts)==1212
    code = ["import GateCNF","namespace RNA.GateData","open RNA.GateCNF",
            "set_option maxRecDepth 32768","def target : List Edge := "+listing(pairs)]
    chunks=[]
    for i in range(0,len(cuts),16):
        tag=f"chunk{i//16}"
        chunks.append(tag)
        code.append("def "+tag+" : List (List Edge) := ["+
                    ",\n".join(listing(x) for x in cuts[i:i+16])+"]")
    code.append("def cuts : List (List Edge) := ["+",".join(chunks)+"].flatten")
    code+=["end RNA.GateData"]
    (root / "GateData.lean").write_text("\n".join(code)+"\n")
if __name__=="__main__": make(Path(__file__).resolve().parent)
