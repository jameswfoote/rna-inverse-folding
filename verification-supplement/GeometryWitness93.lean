import GeometryBridge
import Witness93

namespace RNA.GeometryWitness93
open RNA.GeometryBridge
open RNA.Witness93

/-- The explicit 93-site witness has a compatible physical target matching of 33 pairs.
    Every physical rival reaching 33 pairs has exactly the same chords. -/
theorem unique_physical_witness : PhysicalDesign site 0 93 33 (word.map Prod.snd) := by
  have len : word.length = 93 := RNA.Certificate.span_length _ _ _
  have input : slice site 0 word.length = word := by rw [len]; rfl
  have result := certified_physical_design site 0 word 33 input witness_unique
  rwa [len] at result

end RNA.GeometryWitness93

#print axioms RNA.GeometryWitness93.unique_physical_witness
