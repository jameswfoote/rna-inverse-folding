import GeometryBridge

/-! A proposed rival is supplied as a bracket tree. The checker verifies its span and
    score, checks its trace differs from the target and checks every chord is either a
    target chord or belongs to the indicated set of complementary-site hypotheses. -/
namespace RNA.GateRivals
open RNA.Folding
open RNA.GeometryBridge

abbrev Arc := Nat × Nat

inductive Tree where
  | empty
  | skip (rest : Tree)
  | pair (inside rest : Tree)
  deriving Repr

def Tree.size : Tree → Nat
  | .empty => 0
  | .skip rest => rest.size + 1
  | .pair inside rest => (inside.size + (rest.size + 1)) + 1

def Tree.score : Tree → Nat
  | .empty => 0
  | .skip rest => rest.score
  | .pair inside rest => inside.score + rest.score + 1

def Tree.tags : Tree → List Tok
  | .empty => []
  | .skip rest => .dot :: rest.tags
  | .pair inside rest => .op :: (inside.tags ++ .cl :: rest.tags)

def Tree.allowed (ok : Nat → Nat → Bool) : Tree → Nat → Bool
  | .empty, _ => true
  | .skip rest, s => rest.allowed ok (s+1)
  | .pair inside rest, s =>
    ok s (s+1+inside.size) && inside.allowed ok (s+1) && rest.allowed ok (s+1+inside.size+1)

private theorem surround {α : Type} (f : Nat → α) (s m n : Nat) :
    slice f s ((m+(n+1))+1) = f s :: (slice f (s+1) m ++ f (s+1+m) :: slice f (s+1+m+1) n) := by
  change f s :: slice f (s+1) (m+(n+1)) = _
  have split (y l r : Nat) : slice f y (l+r) = slice f y l ++ slice f (y+l) r := by
    induction l generalizing y with
    | zero => simp [slice]
    | succ l ih =>
      rw [Nat.succ_add,slice,slice,List.cons_append,ih]
      rw [show y+1+l = y+(l+1) by omega]
  rw [split (s+1) m (n+1)]
  rfl

theorem Tree.compatible_parse (tr : Tree) (word : Nat → Site) (s : Nat) (ok : Nat → Nat → Bool)
    (valid : ∀ {a b}, ok a b = true → (word a).1 = complement (word b).1)
    (permitted : tr.allowed ok s = true) :
    ∃ d, Fold (slice word s tr.size) tr.tags tr.score d := by
  induction tr generalizing s with
  | empty => exact ⟨0,.empty⟩
  | skip rest ih =>
    obtain ⟨d,tail⟩ := ih (s+1) permitted
    exact ⟨_, Fold.skip (word s) tail⟩
  | pair inside rest ih₁ ih₂ =>
    simp only [Tree.allowed, Bool.and_eq_true] at permitted
    obtain ⟨_,first⟩ := ih₁ (s+1) permitted.1.2
    obtain ⟨_,last⟩ := ih₂ (s+1+inside.size+1) permitted.2
    rw [Tree.size,surround]
    exact ⟨_,Fold.pair (word s) (word (s+1+inside.size)) (valid permitted.1.1) first last⟩

def check (n p : Nat) (targetTags : List Tok) (targetArc : Nat → Nat → Bool)
    (added : List Arc) (rival : Tree) : Bool :=
  rival.size == n && decide (p ≤ rival.score) && !(rival.tags == targetTags) &&
    rival.allowed (fun a b => targetArc a b || added.contains (a,b)) 0

/-- All bases are arbitrary. A passing geometric test and complementarity at its
    indicated added chords yield an actual distinct matching with at least p pairs. -/
theorem check_sound (n p : Nat) (tags : List Tok) (targetArc : Nat → Nat → Bool)
    (added : List Arc) (rival : Tree) (passed : check n p tags targetArc added rival = true)
    (word : Nat → Site)
    (targetOK : ∀ {a b}, targetArc a b = true → (word a).1 = complement (word b).1)
    (addedOK : ∀ {a b}, (a,b) ∈ added → (word a).1 = complement (word b).1) :
    ∃ N : RNA.Geometry.Folding, Confined N 0 n ∧
      (∀ {a b}, N.edge a b → (word a).1 = complement (word b).1) ∧
      p ≤ (slice (symbol N) 0 n).count .op ∧ slice (symbol N) 0 n ≠ tags := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,Bool.not_eq_true',
    beq_eq_false_iff_ne] at passed
  have len := passed.1.1.1
  have score := passed.1.1.2
  have different := passed.1.2
  have valid : ∀ {a b}, (targetArc a b || added.contains (a,b)) = true →
                          (word a).1 = complement (word b).1 := by
    intro a b h
    simp only [Bool.or_eq_true] at h
    rcases h with allowed | extra
    · exact targetOK allowed
    · exact addedOK (List.contains_iff_mem.mp extra)
  obtain ⟨d,f⟩ := rival.compatible_parse word 0 _ valid passed.2
  have l : (slice word 0 rival.size).length = rival.size := by
    have all (s m : Nat) : (slice word s m).length = m := by
      induction m generalizing s with
      | zero => rfl
      | succ m ih => simp [slice,ih]
    exact all _ _
  have input : slice word 0 (slice word 0 rival.size).length = slice word 0 rival.size := by rw [l]
  obtain ⟨N,conf,validN,trace⟩ := parse_realizes_matching f word 0 input
  rw [l, len] at conf trace
  simp only [Nat.zero_add] at conf
  refine ⟨N,conf,validN,?_,?_⟩
  · rw [trace,parse_pairs_eq_openers f]; exact score
  · rw [trace]; exact different

theorem check_excludes_design (n p : Nat) (tags : List Tok) (targetArc : Nat → Nat → Bool)
    (added : List Arc) (rival : Tree) (passed : check n p tags targetArc added rival = true)
    (word : Nat → Site)
    (targetOK : ∀ {a b}, targetArc a b = true → (word a).1 = complement (word b).1)
    (addedOK : ∀ {a b}, (a,b) ∈ added → (word a).1 = complement (word b).1) :
    ¬ PhysicalDesign word 0 n p tags := by
  obtain ⟨N,conf,validN,score,diff⟩ := check_sound n p tags targetArc added rival passed word targetOK addedOK
  rintro ⟨T,_,_,targetTags,_,unique⟩
  have shifted : Confined N 0 (0+n) := by rw [Nat.zero_add]; exact conf
  have edges := unique N shifted validN score
  have symbols : symbol N = symbol T := by
    funext x
    classical
    simp only [symbol,edges]
  exact diff (by rw [symbols,targetTags])

end RNA.GateRivals

#print axioms RNA.GateRivals.check_excludes_design
