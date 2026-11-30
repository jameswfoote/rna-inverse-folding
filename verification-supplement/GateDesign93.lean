import GatePhysicalBridge
import GateDecision

namespace RNA.GateDesign93
open RNA.Folding RNA.GeometryBridge RNA.GateCNF

/-- Every possible sequence that uniquely designs the fixed 93-site gate has the
    common opening, branch dot, complementary-class and nonconstant sign properties.
    The only native evaluation in the dependence chain verifies the exact CNF's LRAT refutation. -/
theorem physical_gate (word : Nat → Site)
    (design : PhysicalDesign word 0 93 33 (RNA.Witness93.word.map Prod.snd)) :
    (∀ i ∈ openings, (word 6).1 = (word i.val).1) ∧
    (∀ e ∈ branchDots, (word e.1.val).1 = (word e.2.val).1) ∧
    (∀ j ∈ tips, lo (word 6).1 ≠ lo (word j.val).1) ∧
    ((word 10).1 ≠ (word 41).1 ∨ (word 10).1 ≠ (word 72).1) :=
  (good_iff (fun i => (word i.val).1)).mp
    (GatePhysicalBridge.gate_of_unsat GateDecision.exact_unsat word design)

end RNA.GateDesign93
#print axioms RNA.GateDesign93.physical_gate
