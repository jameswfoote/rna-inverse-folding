import GateData
import GeometryWitness93

namespace RNA.GatePhysical
open RNA.Folding RNA.Geometry RNA.GeometryBridge RNA.GateCNF
open RNA.GateData (target)

private def legalPair (e f : Edge) : Bool :=
  decide (e.1.val ≠ f.1.val ∧ e.1.val ≠ f.2.val ∧ e.2.val ≠ f.1.val ∧ e.2.val ≠ f.2.val) &&
  !(decide (e.1.val < f.1.val ∧ f.1.val < e.2.val ∧ e.2.val < f.2.val) ||
    decide (f.1.val < e.1.val ∧ e.1.val < f.2.val ∧ f.2.val < e.2.val))

private theorem orderCheck : target.all (fun e => decide (e.1.val < e.2.val)) = true := by decide
private theorem interCheck :
    target.all (fun e => target.all (fun f => decide (e=f) || legalPair e f)) = true := by decide

private theorem forward {e : Edge} (he : e∈target) : e.1.val < e.2.val := by
  simpa using List.all_eq_true.mp orderCheck e he

private theorem pairSafe {e f : Edge} (he : e∈target) (hf : f∈target) (ne : e≠f) :
    Separate e.1.val e.2.val f.1.val f.2.val ∧ ¬ Interleaves e.1.val e.2.val f.1.val f.2.val := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp interCheck e he) f hf
  simp [legalPair,ne] at h
  unfold Separate Interleaves
  omega

/-- The physical matching encoded solely by the target pairs of the SAT instance. -/
def reference : RNA.Geometry.Folding where
  edge x y := ∃ e∈target, Ends e.1.val e.2.val x y
  symm := by
    rintro a b ⟨e,mem,h⟩
    exact ⟨e,mem,by unfold Ends at *; omega⟩
  irreflexive := by
    rintro a ⟨e,mem,h⟩
    have := forward mem
    unfold Ends at h
    omega
  uniquePartner := by
    rintro a b c ⟨e,mem,h⟩ ⟨f,mem',h'⟩
    by_cases eq : e=f
    · subst f; unfold Ends at *; omega
    · have sep := (pairSafe mem mem' eq).1
      unfold Separate at sep
      unfold Ends at h h'
      omega
  noAlternation := by
    rintro a b c d ab bc cd ⟨e,he,h⟩ ⟨f,hf,h'⟩
    have := forward he
    have := forward hf
    by_cases eq : e=f
    · subst f; unfold Ends at *; omega
    · have nc := (pairSafe he hf eq).2
      unfold Interleaves at nc
      unfold Ends at h h'
      omega

private theorem bounded : Confined reference 0 93 := by
  rintro a b ⟨e,_,h⟩
  have := e.1.isLt
  have := e.2.isLt
  unfold Ends at h
  omega

private def tagOf (i : Nat) : Tok :=
  if target.any (fun e => e.1.val == i) then .op
  else if target.any (fun e => e.2.val == i) then .cl else .dot

private theorem sym_ref (i : Nat) : symbol reference i = tagOf i := by
  unfold tagOf
  split
  · rename_i yes
    obtain ⟨e,mem,left⟩ := List.any_eq_true.mp yes
    have ei : e.1.val=i := beq_iff_eq.mp left
    subst i
    exact symbol_left reference (forward mem) ⟨e,mem,Or.inl ⟨rfl,rfl⟩⟩
  · rename_i no
    split
    · rename_i yes
      obtain ⟨e,mem,right⟩ := List.any_eq_true.mp yes
      have ei : e.2.val=i := beq_iff_eq.mp right
      subst i
      exact symbol_right reference (forward mem) ⟨e,mem,Or.inl ⟨rfl,rfl⟩⟩
    · rename_i no'
      apply symbol_free
      rintro j ⟨e,mem,h⟩
      rcases h with ⟨rfl,_⟩ | ⟨rfl,_⟩
      · exact no (List.any_eq_true.mpr ⟨e,mem,by simp⟩)
      · exact no' (List.any_eq_true.mpr ⟨e,mem,by simp⟩)

private theorem referenceTags :
    slice (symbol reference) 0 93 = RNA.Witness93.word.map Prod.snd := by
  rw [show symbol reference = tagOf from funext sym_ref]
  decide

private theorem at_of_slice_eq {f g : Nat → Tok} {s n i : Nat}
    (same : slice f s n = slice g s n) (lo : s≤i) (hi : i<s+n) : f i = g i := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    obtain ⟨first,rest⟩ := List.cons.inj same
    by_cases eq : i=s
    · exact eq ▸ first
    · exact ih rest (by omega) (by omega)

private noncomputable def dummy (M : RNA.Geometry.Folding) (i : Nat) : Site :=
  (if symbol M i = .cl then Base.U else Base.A,.dot)

private theorem dummy_valid (M : RNA.Geometry.Folding) {a b : Nat} (e : M.edge a b) :
    (dummy M a).1 = complement (dummy M b).1 := by
  by_cases ab : a<b
  · simp [dummy,symbol_left M ab e,symbol_right M ab e,complement]
  · have ne : a≠b := fun eq => M.irreflexive (eq ▸ e)
    have ba : b<a := by omega
    simp [dummy,symbol_left M ba (M.symm e),symbol_right M ba (M.symm e),complement]

/-- Every physical design of the printed 93-position trace satisfies all 33 target
    complementarity clauses, even when its sequence differs from the printed witness. -/
theorem target_compatible (word : Nat → Site)
    (design : PhysicalDesign word 0 93 33 (RNA.Witness93.word.map Prod.snd)) :
    ∀ e∈target, (word e.1.val).1 = complement (word e.2.val).1 := by
  obtain ⟨T,tc,valid,tags,_,_⟩ := design
  have same := tags.trans referenceTags.symm
  have sym : symbol T = symbol reference := by
    funext i
    by_cases hi : i<93
    · exact at_of_slice_eq same (Nat.zero_le i) hi
    · have freeT : ∀ j, ¬ T.edge i j := by intro j edge; have := tc edge; omega
      have freeR : ∀ j, ¬ reference.edge i j := by intro j edge; have := bounded edge; omega
      rw [symbol_free T freeT,symbol_free reference freeR]
  have cn : ∀ {a b}, reference.edge a b → (dummy T a).1 = complement (dummy T b).1 := by
    intro a b edge
    have := dummy_valid reference edge
    simpa only [dummy,sym] using this
  have closedT : ClosedOn T 0 93 := fun _ _ e => tc (T.symm e)
  have closedR : ClosedOn reference 0 93 := fun _ _ e => bounded (reference.symm e)
  have edges := trace_determines_matching T reference (dummy T) (dummy_valid T) cn 0 93 closedT closedR same
  intro e mem
  exact valid ((edges e.1.val e.2.val (Nat.zero_le _) e.1.isLt).mpr ⟨e,mem,Or.inl ⟨rfl,rfl⟩⟩)

end RNA.GatePhysical
#print axioms RNA.GatePhysical.target_compatible
