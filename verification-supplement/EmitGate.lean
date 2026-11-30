import GateData
import Std.Sat.CNF.Dimacs

/-- Export the very formula used in good_of_unsat. -/
def main (args : List String) : IO Unit := do
  let [dest] := args | throw (IO.userError "expected output DIMACS file")
  let f := RNA.GateCNF.formula RNA.GateData.target RNA.GateData.cuts
  IO.FS.writeFile dest f.dimacs
  IO.println s!"Gate formula contains {f.length} clauses."
