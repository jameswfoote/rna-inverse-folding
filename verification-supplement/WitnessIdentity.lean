import Witness93
import Construction

namespace RNA.WitnessIdentity
open RNA.Folding RNA.Witness93

def baseChar : Base → Char
  | .A => 'A' | .C => 'C' | .G => 'G' | .U => 'U'

def printedBranch (before : String) (dot : Char) (after : String) : List Char :=
  before.toList ++ List.replicate 4 'A' ++ [dot] ++
    ['U',dot,'U',dot,'U',dot,'U'] ++ after.toList

theorem displayed_sequence : word.map (fun s => baseChar s.1) =
    printedBranch "AACACC" 'C' "CUUGUGAGAGGUU" ++
    printedBranch "CCCACC" 'C' "CUUGUGAGAGGGG" ++
    printedBranch "UGGAGG" 'G' "GUUCUCACACCCA" := by decide

theorem displayed_target : word.map Prod.snd = Construction.clause (3,3,3) 1 := by decide

end RNA.WitnessIdentity
#print axioms RNA.WitnessIdentity.displayed_sequence
#print axioms RNA.WitnessIdentity.displayed_target
