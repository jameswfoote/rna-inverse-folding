import Geometry
import Mathlib.Tactic

/-! Charging the gaps between successive contacts in a finite noncrossing fold.
A group is an ordered (source strand, partner strand) pair. The sum over
ordered groups charges both sides when both strands are filler strands. -/
namespace RNA.GapCharge
open RNA.Geometry

abbrev Group := ℕ × ℕ

noncomputable def contacts (M : Folding) (κ : ℕ → ℕ) (n : ℕ) (g : Group) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun x => κ x = g.1 ∧ ∃ y < n, M.edge x y ∧ κ y = g.2

theorem contact_spec {M : Folding} {κ : ℕ → ℕ} {n x : ℕ} {g : Group}
    (h : x ∈ contacts M κ n g) : x < n ∧ κ x = g.1 ∧ ∃ y < n, M.edge x y ∧ κ y = g.2 := by
  simpa [contacts] using h

noncomputable def loose (M : Folding) (A : ℕ → Prop) (n : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range n).filter fun x => A x ∧ ∀ y, ¬ M.edge x y

noncomputable def outside (M : Folding) (κ : ℕ → ℕ) (A : ℕ → Prop) (n : ℕ)
    (G : Finset Group) : Finset ℕ := by
  classical
  exact (loose M A n).filter fun x => ∀ g ∈ G, κ x ≠ g.1

noncomputable def leftEnd (s : Finset ℕ) (i : Fin (s.card-1)) : ℕ :=
  s.orderEmbOfFin rfl ⟨i.val, by have := i.isLt; omega⟩
noncomputable def rightEnd (s : Finset ℕ) (i : Fin (s.card-1)) : ℕ :=
  s.orderEmbOfFin rfl ⟨i.val+1, by have := i.isLt; omega⟩

theorem gap_ends (s : Finset ℕ) (i : Fin (s.card-1)) :
    leftEnd s i ∈ s ∧ rightEnd s i ∈ s ∧ leftEnd s i < rightEnd s i := by
  refine ⟨(s.orderIsoOfFin rfl _).property,(s.orderIsoOfFin rfl _).property,?_⟩
  apply (s.orderEmbOfFin rfl).strictMono
  exact Nat.lt_succ_self _

theorem before_gap {s : Finset ℕ} {i j : Fin (s.card-1)} (h : i < j) :
    rightEnd s i ≤ leftEnd s j := by
  apply (s.orderEmbOfFin rfl).monotone
  exact h

theorem gap_index {s : Finset ℕ} {i j : Fin (s.card-1)} {z : ℕ}
    (p : Between (leftEnd s i) (rightEnd s i) z)
    (q : Between (leftEnd s j) (rightEnd s j) z) : i = j := by
  rcases lt_trichotomy i j with ij|ij|ji
  · have := before_gap ij
    unfold Between at p q
    omega
  · exact ij
  · have := before_gap ji
    unfold Between at p q
    omega

/-- If distinct partners induce open gaps on one source strand, their interiors
are disjoint. A trapped A has no partner when neither participating strand
contains its Watson–Crick complement. -/
theorem gap_loose {M : Folding} {κ : ℕ → ℕ} (blocks : MonotoneBlocks κ)
    {n : ℕ} {g : Group} (different : g.1 ≠ g.2) {A U : ℕ → Prop}
    (pair : ∀ x y, M.edge x y → A x → U y)
    (noU : ∀ y, κ y = g.1 ∨ κ y = g.2 → ¬ U y)
    {a b z : ℕ} (ha : a ∈ contacts M κ n g) (hb : b ∈ contacts M κ n g)
    (gap : Between a b z) (az : A z) : z ∈ loose M A n ∧ κ z = g.1 := by
  classical
  obtain ⟨_,a₁,v,_,av,v₂⟩ := contact_spec ha
  obtain ⟨bn,b₁,w,_,bw,w₂⟩ := contact_spec hb
  have kz := (same_block_between blocks (a₁.trans b₁.symm) gap).trans a₁
  refine ⟨?_,kz⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_range.mpr (Nat.lt_trans gap.2 bn),az,?_⟩
  intro y zy
  have whose := partner_group_convex M blocks (a₁.trans b₁.symm) (v₂.trans w₂.symm)
    (by simpa [a₁,v₂] using different) av bw gap zy
  exact noU y (by simpa [a₁,v₂] using whose) (pair z y zy az)

theorem different_groups {M : Folding} {κ : ℕ → ℕ} (blocks : MonotoneBlocks κ)
    {n : ℕ} {g h : Group} (gd : g.1 ≠ g.2) (hd : h.1 ≠ h.2)
    {a b c d z : ℕ}
    (ha : a ∈ contacts M κ n g) (hb : b ∈ contacts M κ n g)
    (hc : c ∈ contacts M κ n h) (h'd : d ∈ contacts M κ n h)
    (p : Between a b z) (q : Between c d z) : g = h := by
  obtain ⟨_,a₁,v,_,av,v₂⟩ := contact_spec ha
  obtain ⟨_,b₁,w,_,bw,w₂⟩ := contact_spec hb
  obtain ⟨_,c₁,x,_,cx,x₂⟩ := contact_spec hc
  obtain ⟨_,d₁,y,_,dy,y₂⟩ := contact_spec h'd
  have gs := (same_block_between blocks (a₁.trans b₁.symm) p).trans a₁
  have hs := (same_block_between blocks (c₁.trans d₁.symm) q).trans c₁
  refine Prod.ext (gs.symm.trans hs) ?_
  by_contra targets
  have disj := distinct_partner_gaps_disjoint M blocks (Nat.lt_trans p.1 p.2)
    (Nat.lt_trans q.1 q.2) (a₁.trans b₁.symm) (c₁.trans d₁.symm)
    (by omega) (v₂.trans w₂.symm) (x₂.trans y₂.symm)
    (by omega) (by omega) (by omega) av bw cx dy
  unfold Between at p q
  omega

/-- For arbitrary finitely many ordered strand pairs, each pair with q contacts
charges q-1 distinct loose sites. Includes separately all loose sites outside
the source strands. The hypotheses state only the letters present between
source contacts, complementary pairing, and absence of complementary sites
on the participating strands. -/
theorem cumulative {M : Folding} {κ : ℕ → ℕ} (blocks : MonotoneBlocks κ)
    {n : ℕ} {A U : ℕ → Prop} (G : Finset Group)
    (diff : ∀ g ∈ G, g.1 ≠ g.2)
    (pair : ∀ x y, M.edge x y → A x → U y)
    (noU : ∀ g ∈ G, ∀ y, κ y = g.1 ∨ κ y = g.2 → ¬ U y)
    (separated : ∀ g ∈ G, ∀ a ∈ contacts M κ n g, ∀ b ∈ contacts M κ n g,
      a < b → ∃ z, Between a b z ∧ A z) :
    (outside M κ A n G).card + ∑ g ∈ G, ((contacts M κ n g).card-1) ≤
      (loose M A n).card := by
  classical
  let I := (g : ↥G) × Fin ((contacts M κ n g.val).card-1)
  let lo (i : I) := leftEnd (contacts M κ n i.1.val) i.2
  let hi (i : I) := rightEnd (contacts M κ n i.1.val) i.2
  have ends (i : I) : lo i ∈ contacts M κ n i.1.val ∧ hi i ∈ contacts M κ n i.1.val ∧
      lo i < hi i := gap_ends _ _
  have existsSite (i : I) : ∃ z, Between (lo i) (hi i) z ∧ A z :=
    separated _ i.1.property _ (ends i).1 _ (ends i).2.1 (ends i).2.2
  let witness := fun i : I => Classical.choose (existsSite i)
  have chosen (i : I) : Between (lo i) (hi i) (witness i) ∧ A (witness i) :=
    Classical.choose_spec (existsSite i)
  have occupied (i : I) : witness i ∈ loose M A n \ outside M κ A n G := by
    have w := gap_loose blocks (diff i.1.val i.1.property) pair (noU _ i.1.property)
      (ends i).1 (ends i).2.1 (chosen i).1 (chosen i).2
    refine Finset.mem_sdiff.mpr ⟨w.1,?_⟩
    intro ho
    have claim := (Finset.mem_filter.mp ho).2
    exact claim i.1.val i.1.property w.2
  have inj : Function.Injective witness := by
    rintro ⟨g,i⟩ ⟨h,j⟩ eq
    have first := (chosen ⟨g,i⟩).1
    have second := (chosen ⟨h,j⟩).1
    rw [←eq] at second
    have same := different_groups blocks (diff g.val g.property) (diff h.val h.property)
      (ends ⟨g,i⟩).1 (ends ⟨g,i⟩).2.1 (ends ⟨h,j⟩).1 (ends ⟨h,j⟩).2.1 first second
    have id : g = h := Subtype.ext same
    subst h
    have ij : i = j := gap_index first second
    subst j
    rfl
  let chooseSite := fun i : I => (⟨witness i,occupied i⟩ : ↥(loose M A n \ outside M κ A n G))
  have count := Fintype.card_le_of_injective chooseSite (by
    intro i j h
    exact inj (congrArg Subtype.val h))
  change Fintype.card ((g : ↥G) × Fin ((contacts M κ n g.val).card-1)) ≤ _ at count
  simp only [Fintype.card_sigma, Fintype.card_fin, Fintype.card_coe] at count
  have sumEq : (∑ g : G, ((contacts M κ n g.val).card-1)) =
      ∑ g ∈ G, ((contacts M κ n g).card-1) := Finset.sum_coe_sort G (fun g => (contacts M κ n g).card-1)
  rw [sumEq] at count
  have addBack := Finset.card_sdiff_add_card_eq_card (show outside M κ A n G ⊆ loose M A n
    from Finset.filter_subset _ _)
  omega

/-- With at most one uncharged contact per ordered group, the sum of actual
contact counts is bounded even if the group list includes empty groups. -/
theorem contacts_minus_groups {M : Folding} {κ : ℕ → ℕ} {n : ℕ} {A : ℕ → Prop}
    (G : Finset Group)
    (gaps : (outside M κ A n G).card + ∑ g ∈ G, ((contacts M κ n g).card-1)
        ≤ (loose M A n).card) :
    (outside M κ A n G).card + ∑ g ∈ G, (contacts M κ n g).card ≤
      (loose M A n).card + G.card := by
  have each (g : Group) : (contacts M κ n g).card ≤ ((contacts M κ n g).card-1)+1 := by omega
  have total := Finset.sum_le_sum (s:=G) (fun g _ => each g)
  simp only [Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,mul_one] at total
  omega


/-- Reversing a group preserves its contact count by the unique-partner map. -/
theorem reverse_count {M : Folding} {κ : ℕ → ℕ} {n : ℕ} (g : Group) :
    (contacts M κ n g.swap).card = (contacts M κ n g).card := by
  classical
  let mate x := if h : ∃ y, M.edge x y then Classical.choose h else x
  have mate_eq {x y} (xy : M.edge x y) : mate x = y := by
    have h : ∃ u, M.edge x u := ⟨y,xy⟩
    simp only [mate,dif_pos h]
    exact M.uniquePartner (Classical.choose_spec h) xy
  have count (k : Group) : (contacts M κ n k).card ≤ (contacts M κ n k.swap).card := by
    apply Finset.card_le_card_of_injOn mate
    · intro x hx
      obtain ⟨xn,x₁,y,yn,xy,y₂⟩ := contact_spec hx
      rw [mate_eq xy]
      change y ∈ contacts M κ n k.swap
      unfold contacts
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr yn,y₂,x,xn,M.symm xy,x₁⟩
    · intro x hx y hy eq
      obtain ⟨_,_,u,_,xu,_⟩ := contact_spec hx
      obtain ⟨_,_,v,_,yv,_⟩ := contact_spec hy
      rw [mate_eq xu,mate_eq yv] at eq
      subst v
      exact M.uniquePartner (M.symm xu) (M.symm yv)
  exact le_antisymm (count g.swap) (count g)

/-- When both strands are fillers use groups in both orientations; for
filler-terminal and filler-spine use only the filler-to-partner orientation.
The three resulting class counts then occur with coefficients 2,1,1. -/
theorem oriented_total {M : Folding} {κ : ℕ → ℕ} {n : ℕ} (P T Y : Finset Group)
    (order : ∀ g ∈ P, g.1 < g.2)
    (apartT : Disjoint (P ∪ P.image Prod.swap) T)
    (apartY : Disjoint (P ∪ P.image Prod.swap ∪ T) Y) :
    let k := fun g => (contacts M κ n g).card
    ∑ g ∈ (P ∪ P.image Prod.swap ∪ T ∪ Y), k g =
      2*(∑ g ∈ P, k g) + (∑ g ∈ T, k g) + ∑ g ∈ Y, k g := by
  dsimp only
  have apart : Disjoint P (P.image Prod.swap) := by
    refine Finset.disjoint_left.mpr ?_
    intro g hg h
    obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp h
    subst g
    have h₁ := order _ hg
    have h₂ := order _ hk
    exact (Nat.lt_asymm h₂) h₁
  rw [Finset.sum_union apartY,Finset.sum_union apartT,Finset.sum_union apart,
    Finset.sum_image (fun _ _ _ _ e => Prod.swap_injective e)]
  simp_rw [reverse_count]
  rw [two_mul]

/-- Number of possible ordered group labels on finite sets of filler,
terminal and spine blocks. For the first round take no terminal/spine groups. -/
theorem group_budget {G : Finset Group} (f t s : Finset ℕ)
    (used : G ⊆ f.offDiag ∪ (f ×ˢ t) ∪ (f ×ˢ s)) :
    G.card ≤ f.card*(f.card-1) + f.card*t.card + f.card*s.card := by
  have h := Finset.card_le_card used
  have h₁ := Finset.card_union_le f.offDiag ((f ×ˢ t))
  have h₂ := Finset.card_union_le (f.offDiag ∪ (f ×ˢ t)) ((f ×ˢ s))
  simp only [Finset.offDiag_card,Finset.card_product] at h₁ h₂
  rw [Nat.mul_sub, Nat.mul_one]
  omega

/-- Global charged-site inequality for unordered filler/filler contacts F
and oriented filler/terminal and filler/spine contacts T,Y. Set either
of the two latter group sets to empty for the first score comparison. -/
theorem charged_bound {M : Folding} {κ : ℕ → ℕ} (blocks : MonotoneBlocks κ)
    {n : ℕ} {A U : ℕ → Prop} (G P T Y : Finset Group) (f t s : Finset ℕ)
    (groups : G = P ∪ P.image Prod.swap ∪ T ∪ Y)
    (order : ∀ g ∈ P, g.1 < g.2)
    (apartT : Disjoint (P ∪ P.image Prod.swap) T)
    (apartY : Disjoint (P ∪ P.image Prod.swap ∪ T) Y)
    (used : G ⊆ f.offDiag ∪ (f ×ˢ t) ∪ (f ×ˢ s))
    (diff : ∀ g ∈ G, g.1 ≠ g.2)
    (pair : ∀ x y, M.edge x y → A x → U y)
    (noU : ∀ g ∈ G, ∀ y, κ y = g.1 ∨ κ y = g.2 → ¬ U y)
    (separated : ∀ g ∈ G, ∀ a ∈ contacts M κ n g, ∀ b ∈ contacts M κ n g,
      a < b → ∃ z, Between a b z ∧ A z) :
    let k := fun g => (contacts M κ n g).card
    (outside M κ A n G).card + 2*(∑ g ∈ P, k g) + (∑ g ∈ T, k g) + (∑ g ∈ Y, k g)
      ≤ (loose M A n).card + (f.card*(f.card-1) + f.card*t.card + f.card*s.card) := by
  dsimp only
  have gaps := cumulative blocks G diff pair noU separated
  have count := contacts_minus_groups G gaps
  have total := oriented_total (M:=M) (κ:=κ) (n:=n) P T Y order apartT apartY
  dsimp only at total
  rw [← groups] at total
  rw [total] at count
  have cap := group_budget f t s used
  omega

#print axioms cumulative
#print axioms contacts_minus_groups
#print axioms reverse_count
#print axioms oriented_total
#print axioms group_budget
#print axioms charged_bound
end RNA.GapCharge
