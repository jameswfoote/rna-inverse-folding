import GeometryBridge
namespace RNA.Saturated
open RNA.Folding RNA.GeometryBridge
abbrev Mating := RNA.Geometry.Folding

/-- A walk with locally distinct labelled exits has this inverse-step rule:
    a step ending at a face can be retraced by just its complementary exit.
    The function's values can be vertices of the target face tree. -/
def InverseStep {V : Type} (face : Nat → V) (word : Nat → Base) (n : Nat) : Prop :=
  ∀ i j, i<n → j<n → face (i+1) = face j → word i = complement (word j) →
    face i = face (j+1)

theorem inside {M : Mating} {i j : Nat} (ij : M.edge i j) (lt : i<j) :
    ClosedOn M (i+1) (j-(i+1)) := by
  intro x y hx₁ hx₂ xy
  have h := RNA.Geometry.inside_closed M ij xy (show RNA.Geometry.Between i j x from ⟨by omega,by omega⟩)
  exact ⟨by have := h.1; omega, by have := h.2; omega⟩

theorem afterPair {M : Mating} {i j n : Nat} (ij : M.edge i j) (lt : i<j)
    (hj : j<i+n) (closed : ClosedOn M i n) : ClosedOn M (j+1) (i+n-(j+1)) := by
  intro x y hx₁ hx₂ xy
  obtain ⟨a,b⟩ := closed (by omega) (by omega) xy
  have ne₁ : y ≠ i := by
    rintro rfl; have := M.uniquePartner (M.symm xy) ij; omega
  have ne₂ : y ≠ j := by
    rintro rfl; have := M.uniquePartner (M.symm xy) (M.symm ij); omega
  have notWithin : ¬ (i<y ∧ y<j) := by
    intro hy
    have h := RNA.Geometry.inside_closed M ij (M.symm xy) hy
    have := h.2; omega
  exact ⟨by omega, by omega⟩

/-- A perfectly matched closed subword returns to its starting face. -/
theorem returns_home {V : Type} (M : Mating) (word : Nat → Base) (face : Nat → V) (N : Nat)
    (backtrack : InverseStep face word N)
    (compat : ∀ {i j}, M.edge i j → word i = complement (word j)) :
    ∀ n s, s+n≤N → ClosedOn M s n → (∀ i, s≤i → i<s+n → ∃ j, M.edge i j) →
       face s = face (s+n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s hN closed perfect
    cases n with
    | zero => rfl
    | succ n =>
      obtain ⟨j,sj⟩ := perfect s (by omega) (by omega)
      obtain ⟨hl,hr⟩ := closed (by omega) (by omega) sj
      have neq : s≠j := by rintro rfl; exact M.irreflexive sj
      have lt : s<j := by omega
      have int := ih (j-(s+1)) (by omega) (s+1) (by omega) (inside sj lt)
         (fun i a b => perfect i (by omega) (by omega))
      have er : s+1+(j-(s+1)) = j := by omega
      rw [er] at int
      have outer := ih (s+(n+1)-(j+1)) (by omega) (j+1) (by omega)
          (afterPair sj lt hr closed) (fun i a b => perfect i (by omega) (by omega))
      have eg : j+1+(s+(n+1)-(j+1)) = s+(n+1) := by omega
      rw [eg] at outer
      exact (backtrack s j (by omega) (by omega) int (compat sj)).trans outer

/-- Each directed edge in the target contour has one reverse occurrence.
    A rival on the paired-site projection that saturates the sites must
    use those prescribed edges. -/
theorem perfect_edges_forced {V : Type} (M : Mating) (word : Nat → Base)
    (face : Nat → V) (targetEdge : Nat → Nat → Prop) (N : Nat)
    (backtrack : InverseStep face word N)
    (identify : ∀ i j, i<j → j<N → face (i+1)=face j → face i=face (j+1) → targetEdge i j)
    (compat : ∀ {i j}, M.edge i j → word i = complement (word j))
    (perfect : ∀ i, i<N → ∃ j, M.edge i j) :
    ∀ i j, i<j → j<N → M.edge i j → targetEdge i j := by
  intro i j lt hj ij
  have ret := returns_home M word face N backtrack compat (j-(i+1)) (i+1)
    (by omega) (inside ij lt) (fun x _ h => perfect x (by omega))
  rw [show i+1+(j-(i+1))=j by omega] at ret
  exact identify i j lt hj ret (backtrack i j (by omega) hj ret (compat ij))

end RNA.Saturated
#print axioms RNA.Saturated.perfect_edges_forced
