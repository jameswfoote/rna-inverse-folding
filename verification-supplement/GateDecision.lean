import GateData
import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/-! The inputs to the checker are the very formula built from the target and
cuts, and an embedded LRAT certificate. Native reduction is a disclosed trust
assumption of this theorem; the SAT solver and trimming utility are untrusted. -/
namespace RNA.GateDecision
open Std.Tactic.BVDecide

def certificate : Array LRAT.IntAction :=
  (LRAT.parseLRATProof (include_str "Gate93.lean.lrat").toUTF8).toOption.getD #[]

theorem exact_unsat : (GateCNF.formula GateData.target GateData.cuts).Unsat := by
  apply LRAT.check_sound certificate
  native_decide

end RNA.GateDecision
#print axioms RNA.GateDecision.exact_unsat
