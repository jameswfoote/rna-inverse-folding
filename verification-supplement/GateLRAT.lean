import Std.Sat.CNF.Dimacs
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

namespace RNA.GateLRAT
open Std.Sat Std.Tactic.BVDecide

/-- Read DIMACS without changing clause order; LRAT hints index that order.
DIMACS literal k denotes Lean variable |k|-1, matching CNF.dimacs. -/
def parseDimacs (text : String) : Except String (CNF Nat) := do
  let mut header : Option (Nat × Nat) := none
  let mut clauses : Array (CNF.Clause Nat) := #[]
  let mut clause : Array (Literal Nat) := #[]
  for line in text.splitOn "\n" do
    let words := (line.splitToList Char.isWhitespace).filter (· != "")
    match words with
    | [] | "c" :: _ => continue
    | ["p","cnf",n,m] =>
      if header.isSome then throw "duplicate DIMACS header"
      let some n := n.toNat? | throw "invalid DIMACS variable count"
      let some m := m.toNat? | throw "invalid DIMACS clause count"
      header := some (n,m)
    | words =>
      let some (n,_) := header | throw "expected DIMACS header"
      for w in words do
        let some k := w.toInt? | throw s!"invalid literal {w}"
        if k = 0 then
          clauses := clauses.push clause.toList
          clause := #[]
        else
          if k.natAbs > n then throw s!"variable {k.natAbs} exceeds header"
          clause := clause.push (k.natAbs-1,0 < k)
  let some (_,m) := header | throw "missing DIMACS header"
  if !clause.isEmpty then throw "missing clause terminator"
  if clauses.size != m then throw s!"expected {m} clauses, read {clauses.size}"
  return clauses.toList

theorem dimacs_offset (i : Nat) : (i+1)-1 = i := by omega

def checkFiles (dimacs proof : System.FilePath) (canonical : Bool) : IO Unit := do
  let text ← IO.FS.readFile dimacs
  let .ok cnf := parseDimacs text | throw (IO.userError "invalid DIMACS input")
  if canonical && cnf.dimacs != text then
    throw (IO.userError "parsed formula differs from its canonical DIMACS serialization")
  let .ok actions := LRAT.parseLRATProof (← IO.FS.readBinFile proof)
    | throw (IO.userError "invalid LRAT input")
  if !LRAT.check actions cnf then throw (IO.userError "LRAT check rejected the proof")
  IO.println s!"LRAT accepted {actions.size} actions for {cnf.length} clauses."

end RNA.GateLRAT

def main (args : List String) : IO UInt32 := do
  match args with
  | [dimacs,proof] => RNA.GateLRAT.checkFiles dimacs proof false
  | ["--canonical",dimacs,proof] => RNA.GateLRAT.checkFiles dimacs proof true
  | _ => throw (IO.userError "expected [--canonical] formula.cnf certificate.lrat")
  return 0
