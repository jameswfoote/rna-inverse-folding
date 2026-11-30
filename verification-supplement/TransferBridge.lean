import FlowHall
import Geometry
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Finset.Lattice.Fold

/-! From integral allocation to contact multiplicities and a score on concrete
edge slots. A block-pair group is occupied precisely when it is in the frozen
support, including when the residual allocation sends it zero units. -/
namespace RNATransfer

theorem allocation_matrix {d : Arm → Nat} {c : Column → Nat} {edges : Arm → Finset Column}
    (allocation : Allocation d c edges) :
    ∃ m : Arm → Column → Nat,
      (∀ i, ∑ j, m i j = d i) ∧ (∀ j, (∑ i, m i j) ≤ c j) ∧
      (∀ i j, j ∉ edges i → m i j = 0) := by
  classical
  obtain ⟨f, inj, legal⟩ := allocation
  let m (i : Arm) (j : Column) := ∑ k : Fin (d i), if (f ⟨i,k⟩).1 = j then 1 else 0
  refine ⟨m, ?_, ?_, ?_⟩
  · intro i
    simp only [m]
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq]
  · intro j
    let fiber := (Finset.univ : Finset (Slots d)).filter (fun v => (f v).1 = j)
    have subset : fiber.image f ⊆ slotsOf c {j} := by
      intro v hv
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hv
      exact (mem_slotsOf ..).mpr (Finset.mem_singleton.mpr (Finset.mem_filter.mp hu).2)
    have equal : (∑ i, m i j) = fiber.card := by
      change (∑ i, ∑ k : Fin (d i), if (f ⟨i,k⟩).1 = j then 1 else 0) = _
      rw [← Fintype.sum_sigma']
      exact Finset.sum_boole _ _
    simpa [equal, Finset.card_image_of_injective _ inj] using Finset.card_le_card subset
  · intro i j out
    apply Finset.sum_eq_zero
    intro k _
    have h : (f ⟨i,k⟩).1 ≠ j := fun h => out (h ▸ legal ⟨i,k⟩)
    simp [h]

/-- The unreserved contact matrix counts the reserved unit on every edge in
addition to its residual allocation. Cells outside the given support vanish. -/
theorem group_counts_of_allocation (a b c t : Int) (edges : Arm → Finset Column)
    (delta rowCore rod : Arm → Int) (colCore : Column → Int)
    (d : Arm → Nat) (cap : Column → Nat)
    (hd : ∀ i, (d i : Int) = armHeight a b c i + frozenRow edges delta rowCore rod i)
    (hc : ∀ j, (cap j : Int) = columnHeight a b c t j + frozenCol edges colCore j)
    (allocation : Allocation d cap edges) :
    ∃ g : Arm → Column → Nat,
      (∀ i j, 0 < g i j ↔ j ∈ edges i) ∧
      (∀ i, (∑ j, (g i j : Int)) + rowCore i + rod i = armHeight a b c i + delta i) ∧
      (∀ j, (∑ i, (g i j : Int)) + colCore j ≤ columnHeight a b c t j) := by
  obtain ⟨m, rows, cols, outside⟩ := allocation_matrix allocation
  let g (i : Arm) (j : Column) := m i j + if j ∈ edges i then 1 else 0
  have cast (i : Arm) (j : Column) : (g i j : Int) = (m i j : Int) + mark edges i j := by
    by_cases e : j ∈ edges i <;> simp [g, mark, e]
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i j
    by_cases e : j ∈ edges i <;> simp [e, g, outside]
  · intro i
    have hr : (∑ j, (m i j : Int)) = d i := by exact_mod_cast rows i
    have h := hd i
    unfold frozenRow at h
    simp only [cast, Finset.sum_add_distrib]
    change (∑ j, (m i j : Int)) + rowReserved edges i + rowCore i + rod i = _
    omega
  · intro j
    have hcol : (∑ i, (m i j : Int)) ≤ cap j := by exact_mod_cast cols j
    have h := hc j
    unfold frozenCol at h
    simp only [cast, Finset.sum_add_distrib]
    change (∑ i, (m i j : Int)) + colReserved edges j + colCore j ≤ _
    omega

/-- The count of individual new pairs from their four disjoint kinds.
Row–column and row–core pairs are each counted once, as is each complete
row–row pair. The last term counts all pairs avoiding the three rows. -/
theorem score_surplus (g : Arm → Column → Nat) (rowCore rod height delta : Arm → Int)
    (F q : Int) (hrod : (∑ i, rod i) = 2*F)
    (hrows : ∀ i, (∑ j, (g i j : Int)) + rowCore i + rod i = height i + delta i) :
    ((∑ i, ∑ j, (g i j : Int)) + (∑ i, rowCore i) + F + q) - ((∑ i, height i) + 21)
       = (∑ i, delta i) - F + q - 21 := by
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset Arm)) rfl (fun i _ => hrows i)
  simp only [Finset.sum_add_distrib] at h
  omega

open RNA.Geometry

/-- Replacing every template endpoint by an ordered run of new endpoints
preserves planarity when ranks at opposite ends are paired in reverse.
The template can be any finite family of distinct chords of an actual folding.
Only relative order between distinct runs and strict order inside them is
required of the new site placements. -/
theorem expand_template {G : Type} [Fintype G] [DecidableEq G]
    (T : Folding) (p : G × Bool → Nat) (distinct : Function.Injective p)
    (order : ∀ g, p (g,false) < p (g,true)) (chord : ∀ g, T.edge (p (g,false)) (p (g,true)))
    (m : G → Nat) (site : (g : G) → Bool → Fin (m g) → Nat)
    (ranks : ∀ g b, StrictMono (site g b))
    (between : ∀ (g h : G) (b c : Bool) (k : Fin (m g)) (l : Fin (m h)),
      p (g,b) < p (h,c) → site g b k < site h c l) :
    let lo (v : Slots m) := site v.1 false v.2
    let hi (v : Slots m) := site v.1 true v.2.rev
    ∃ M : Folding, (∀ x y, M.edge x y ↔ Drawn lo hi x y) ∧
      ∃ pairs : Finset (Nat × Nat),
        pairs.card = ∑ g, m g ∧ ∀ x y, (x,y) ∈ pairs ↔ x < y ∧ M.edge x y := by
  classical
  let lo (v : Slots m) := site v.1 false v.2
  let hi (v : Slots m) := site v.1 true v.2.rev
  let label (a : Slots m × Bool) := p (a.1.1,a.2)
  let loc (a : Slots m × Bool) := site a.1.1 a.2 a.1.2
  let κ (x : Nat) := (Finset.univ.filter (fun a : Slots m × Bool => loc a ≤ x)).sup label
  have mono : MonotoneBlocks κ := by
    intro x y h
    apply Finset.sup_mono
    intro a ha
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp ha).2 h⟩
  have atSite (g : G) (b : Bool) (k : Fin (m g)) : κ (site g b k) = p (g,b) := by
    apply le_antisymm
    · apply Finset.sup_le
      intro a ha
      by_contra! lt
      have h := between g a.1.1 b a.2 k a.1.2 lt
      exact (not_lt_of_ge (Finset.mem_filter.mp ha).2) h
    · exact Finset.le_sup (f := label) (b := ((⟨g,k⟩ : Slots m),b))
                    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)
  have ltag (v : Slots m) : κ (lo v) = p (v.1,false) := atSite ..
  have htag (v : Slots m) : κ (hi v) = p (v.1,true) := atSite ..
  have cross (v w : Slots m) : lo v ≠ hi w := by
    intro hw
    have h := distinct ((ltag v).symm.trans ((congrArg κ hw).trans (htag w)))
    have := congrArg Prod.snd h
    contradiction
  have lo_inj : Function.Injective lo := by
    rintro ⟨g,k⟩ ⟨h,l⟩ he
    have eq := distinct ((ltag ⟨g,k⟩).symm.trans ((congrArg κ he).trans (ltag ⟨h,l⟩)))
    have gh : g = h := congrArg Prod.fst eq
    subst h
    have kl := (ranks g false).injective he
    cases kl
    rfl
  have hi_inj : Function.Injective hi := by
    rintro ⟨g,k⟩ ⟨h,l⟩ he
    have eq := distinct ((htag ⟨g,k⟩).symm.trans ((congrArg κ he).trans (htag ⟨h,l⟩)))
    have gh : g = h := congrArg Prod.fst eq
    subst h
    have kl : k = l := Fin.rev_injective ((ranks g true).injective he)
    cases kl
    rfl
  have tagG {g h : G} {b : Bool} (eq : p (g,b) = p (h,b)) : g = h :=
    congrArg Prod.fst (distinct eq)
  have lay : Layout κ lo hi := by
    constructor
    · intro v
      simpa only [ltag,htag] using order v.1
    · intro v w vw
      exact ⟨fun h => vw (lo_inj h), cross _ _, (cross _ _).symm, fun h => vw (hi_inj h)⟩
    · intro v w
      simp only [ltag,htag,Interleaves]
      rintro (⟨x,y,z⟩ | ⟨x,y,z⟩)
      · exact T.noAlternation x y z (chord _) (chord _)
      · exact T.noAlternation x y z (chord _) (chord _)
    · intro v w eq lt
      simp only [ltag,htag] at eq lt
      have gh := tagG eq
      rw [gh] at lt
      omega
    · intro v w eq lt
      simp only [ltag,htag] at eq lt
      have gh := tagG eq
      rw [gh] at lt
      omega
    · intro v w eq
      simp only [ltag,htag] at eq
      have := congrArg Prod.snd (distinct eq)
      contradiction
    · rintro ⟨g,k⟩ ⟨h,l⟩ eq _
      simp only [ltag] at eq
      have gh : g = h := tagG eq
      subst h
      change site g false k < site g false l ↔ site g true l.rev < site g true k.rev
      rw [(ranks g false).lt_iff_lt, (ranks g true).lt_iff_lt, Fin.rev_lt_rev]
  obtain ⟨M,hM⟩ := realize_layout mono lay
  let pair (v : Slots m) := (lo v, hi v)
  have pinj : Function.Injective pair := fun _ _ h => lo_inj (congrArg Prod.fst h)
  have forward (v : Slots m) := site_before_of_block_before mono (lay.forward v)
  refine ⟨M, hM, Finset.univ.image pair, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ pinj]
    simp [Slots, Fintype.card_sigma]
  · intro x y
    constructor
    · intro h
      obtain ⟨v,_,hv⟩ := Finset.mem_image.mp h
      have hx : lo v = x := congrArg Prod.fst hv
      have hy : hi v = y := congrArg Prod.snd hv
      exact ⟨hx ▸ hy ▸ forward v, (hM x y).mpr ⟨v,Or.inl ⟨hx,hy⟩⟩⟩
    · rintro ⟨lt,edge⟩
      obtain ⟨v,h | h⟩ := (hM x y).mp edge
      · exact Finset.mem_image.mpr ⟨v,Finset.mem_univ _,Prod.ext h.1 h.2⟩
      · have := forward v
        obtain ⟨_,_⟩ := h
        omega

/-- Within each block, runs are ordered by their occupied representative
site in the old matching. Their new start indices are the prefix sums of
their new multiplicities. -/
def prior {E : Type} [Fintype E] (block old : E → Nat) (e : E) : Finset E :=
  Finset.univ.filter fun f => block f = block e ∧ old f < old e

def runStart {E : Type} [Fintype E] (block old weight : E → Nat) (e : E) : Nat :=
  ∑ f ∈ prior block old e, weight f

def totalRequests {E : Type} [Fintype E] (block weight : E → Nat) (b : Nat) : Nat :=
  ∑ f ∈ Finset.univ.filter (fun f => block f = b), weight f

theorem run_bounds {E : Type} [Fintype E] [DecidableEq E] (block old weight : E → Nat) (e : E) :
    runStart block old weight e + weight e ≤ totalRequests block weight (block e) ∧
    ∀ f, block f = block e → old e < old f →
      runStart block old weight e + weight e ≤ runStart block old weight f := by
  have he : e ∉ prior block old e := by simp [prior]
  have eq : (∑ k ∈ insert e (prior block old e), weight k) =
      runStart block old weight e + weight e := by simp [he,runStart,Nat.add_comm]
  rw [← eq]
  constructor
  · apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro x hx
    obtain rfl | h := Finset.mem_insert.mp hx
    · simp
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.1⟩
  · intro f hb ef
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.zero_le _)
    intro x hx
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    obtain rfl | h := Finset.mem_insert.mp hx
    · exact ⟨hb.symm,ef⟩
    · obtain ⟨hB,ho⟩ := (Finset.mem_filter.mp h).2
      exact ⟨hB.trans hb.symm, lt_trans ho ef⟩

/-- Build the ordered placements used by expand_template from local increasing
subsequences in separated representative blocks. Copy k in a run is explicitly
placed at the local request index runStart + k. -/
theorem sites_from_blocks {E : Type} [Fintype E] [DecidableEq E]
    (block old weight : E → Nat) (start width : Nat → Nat)
    (ordered : ∀ e f, old e < old f → block e ≤ block f)
    (separated : ∀ b c, b < c → start b + width b ≤ start c)
    (pos : (b : Nat) → Fin (totalRequests block weight b) → Nat)
    (strict : ∀ b, StrictMono (pos b)) (fits : ∀ b i, pos b i < width b) :
    ∃ site : (e : E) → Fin (weight e) → Nat,
      (∀ e, StrictMono (site e)) ∧
      (∀ e f (k : Fin (weight e)) (l : Fin (weight f)), old e < old f → site e k < site f l) ∧
      ∀ e (k : Fin (weight e)), ∃ i : Fin (totalRequests block weight (block e)),
        i.val = runStart block old weight e + k.val ∧ site e k = start (block e) + pos (block e) i := by
  let idx (e : E) (k : Fin (weight e)) : Fin (totalRequests block weight (block e)) :=
    ⟨runStart block old weight e + k.val,
      lt_of_lt_of_le (Nat.add_lt_add_left k.isLt _) (run_bounds block old weight e).1⟩
  let site (e : E) (k : Fin (weight e)) := start (block e) + pos (block e) (idx e k)
  refine ⟨site, ?_, ?_, fun e k => ⟨idx e k,rfl,rfl⟩⟩
  · intro e i j h
    apply Nat.add_lt_add_left
    apply strict
    exact Nat.add_lt_add_left h _
  · intro e f k l h
    have blk := ordered e f h
    by_cases eq : block f = block e
    · have dis := (run_bounds block old weight e).2 f eq h
      have rank : (idx e k).val < (idx f l).val := by
        dsimp [idx]
        omega
      change start (block e) + pos (block e) (idx e k) < start (block f) + pos (block f) (idx f l)
      generalize idx e k = i at rank ⊢
      generalize idx f l = j at rank ⊢
      generalize block e = b at *
      generalize block f = c at *
      subst c
      exact Nat.add_lt_add_left (strict _ rank) _
    · have bound := fits (block e) (idx e k)
      have gap := separated (block e) (block f) (by omega)
      dsimp [site]
      omega

/-- Extract the actual increasing site indices witnessed by the alternating
subsequence predicate, including the exact letter carried by every site. -/
theorem sites_of_fits (start limit : Nat) (xs : List Bool) (fit : Fits start limit xs) :
    ∃ pos : Fin xs.length → Nat, StrictMono pos ∧
      ∀ i, start ≤ pos i ∧ pos i < limit ∧ letterAt (pos i) = xs[i] := by
  induction xs generalizing start with
  | nil =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | cons x xs ih =>
    obtain ⟨j,sj,jl,letter,tail⟩ := fit
    obtain ⟨pos,strict,bounds⟩ := ih (j+1) tail
    let place : Fin (x::xs).length → Nat := Fin.cases j pos
    refine ⟨place, ?_, ?_⟩
    · intro i k
      refine Fin.cases ?_ (fun u => ?_) i <;> refine Fin.cases ?_ (fun v => ?_) k
      · intro h
        exact (lt_irrefl _ h).elim
      · intro _
        exact (bounds v).1
      · intro h
        exact (Fin.not_lt_zero _ h).elim
      · intro h
        exact strict (Fin.succ_lt_succ_iff.mp h)
    · intro i
      refine Fin.cases ?_ (fun v => ?_) i
      · exact ⟨sj,jl,letter⟩
      · obtain ⟨h₀,h₁,h₂⟩ := bounds v
        exact ⟨by change start ≤ pos v; omega,h₁,h₂⟩

/-- The source arm's ordered group letters and the row occupancy identity
suffice to place every requested copy at a legal representative site. -/
theorem transferred_arm_sites (oldG newG : List (Bool × Nat))
    (oldH newH : Nat) (δ : Int) (ho : 0 < oldH) (hn : 0 < newH)
    (letters : oldG.map Prod.fst = newG.map Prod.fst)
    (olen : ((expandGroups oldG).length : Int) = (oldH : Int)+δ)
    (nlen : ((expandGroups newG).length : Int) = (newH : Int)+δ)
    (fit : Fits 0 (2*oldH-1) (expandGroups oldG)) :
    ∃ pos : Fin (expandGroups newG).length → Nat, StrictMono pos ∧ ∀ i,
      pos i < 2*newH-1 ∧ letterAt (pos i) = (expandGroups newG)[i] := by
  have bound := (alternating_arm_capacity ho _ δ olen).mp fit
  rw [savings_of_groups,letters,← savings_of_groups] at bound
  have nfit := (alternating_arm_capacity hn _ δ nlen).mpr bound
  obtain ⟨pos,strict,legal⟩ := sites_of_fits _ _ _ nfit
  exact ⟨pos,strict,fun i => (legal i).2⟩

/-- One group for each variable block pair and one for each frozen group.
Zero cells are retained in the indexing type but have no edge slots. -/
def allCounts {X : Type} (g : Arm → Column → Nat) (frozen : X → Nat) :
    (Arm × Column) ⊕ X → Nat := Sum.elim (fun e => g e.1 e.2) frozen

theorem physical_score {X : Type} [Fintype X] (g : Arm → Column → Nat) (frozen : X → Nat)
    (rowCore rod height delta : Arm → Int) (F q : Int)
    (hfixed : (∑ x, (frozen x : Int)) = (∑ i, rowCore i) + F + q)
    (hrod : (∑ i, rod i) = 2*F)
    (hrows : ∀ i, (∑ j, (g i j : Int)) + rowCore i + rod i = height i + delta i) :
    ((∑ grp, allCounts g frozen grp : Nat) : Int) - ((∑ i, height i) + 21) =
       (∑ i, delta i) - F + q - 21 := by
  have h := score_surplus g rowCore rod height delta F q hrod hrows
  rw [Nat.cast_sum,Fintype.sum_sum_type]
  simp only [allCounts, Sum.elim_inl, Sum.elim_inr]
  rw [Fintype.sum_prod_type,hfixed]
  change ((∑ i, ∑ j, (g i j : Int)) + ((∑ i, rowCore i) + F + q)) - ((∑ i, height i) + 21) = _
  omega

theorem same_positive_groups {X : Type} {g g' : Arm → Column → Nat}
    (frozen : X → Nat) {edges : Arm → Finset Column}
    (supp : ∀ i j, 0 < g i j ↔ j ∈ edges i) (supp' : ∀ i j, 0 < g' i j ↔ j ∈ edges i)
    (e : (Arm × Column) ⊕ X) : 0 < allCounts g frozen e ↔ 0 < allCounts g' frozen e := by
  cases e with
  | inl ij => exact (supp ij.1 ij.2).trans (supp' ij.1 ij.2).symm
  | inr x => rfl

/-- A marked endpoint of a positive group forces the realized fold to differ
from the target. The mark can mean a frozen core dot, terminal site or filler
letter, according to the group and the actual placement. -/
theorem distinct_of_dot_group {G : Type} (m : G → Nat) (lo hi : Slots m → Nat)
    (M target : Folding) (drawn : ∀ x y, M.edge x y ↔ Drawn lo hi x y)
    (dot : Nat → Prop) (unpaired : ∀ x, dot x → ∀ y, ¬ target.edge x y)
    (g : G) (positive : 0 < m g)
    (marked : ∀ k : Fin (m g), dot (lo ⟨g,k⟩) ∨ dot (hi ⟨g,k⟩)) :
    ∃ x y, M.edge x y ∧ dot x ∧ ¬ target.edge x y := by
  let k : Fin (m g) := ⟨0,positive⟩
  let v : Slots m := ⟨g,k⟩
  have edge : M.edge (lo v) (hi v) := (drawn _ _).mpr ⟨v, Or.inl ⟨rfl,rfl⟩⟩
  rcases marked k with h | h
  · exact ⟨_,_,edge,h,unpaired _ h _⟩
  · exact ⟨_,_,M.symm edge,h,unpaired _ h _⟩

abbrev Occupied {G : Type} (m : G → Nat) := {g : G // 0 < m g}

abbrev occupiedCount {G : Type} (m : G → Nat) (e : Occupied m) := m e.1

theorem sum_occupied {G : Type} [Fintype G] (m : G → Nat) :
    (∑ g : Occupied m, occupiedCount m g) = ∑ g, m g := by
  have hz : (∑ g : {x : G // ¬ 0 < m x}, m g.1) = 0 :=
    Finset.sum_eq_zero (fun i _ => Nat.eq_zero_of_not_pos i.2)
  have h := Fintype.sum_subtype_add_sum_subtype (fun g => 0 < m g) m
  simpa [hz] using h

/-- Reconstruction on the occupied groups only. The supplied group labels
are individual positions in the old fold; zero matrix cells need no template
chords. The output gives the exact score surplus as a cardinality of actual
pairs and exhibits a target dot paired by the new fold. -/
theorem realize_scored_competitor {X : Type} [Fintype X] [DecidableEq X]
    (oldG g : Arm → Column → Nat) (frozen : X → Nat) (edges : Arm → Finset Column)
    (oldSupp : ∀ i j, 0 < oldG i j ↔ j ∈ edges i)
    (supp : ∀ i j, 0 < g i j ↔ j ∈ edges i)
    (rowCore rod height delta : Arm → Int) (F q : Int)
    (hfixed : (∑ x, (frozen x : Int)) = (∑ i, rowCore i) + F + q)
    (hrod : (∑ i, rod i) = 2*F)
    (hrows : ∀ i, (∑ j, (g i j : Int)) + rowCore i + rod i = height i + delta i)
    (T target : Folding)
    (p : Occupied (allCounts g frozen) × Bool → Nat) (distinct : Function.Injective p)
    (order : ∀ g, p (g,false) < p (g,true)) (chord : ∀ g, T.edge (p (g,false)) (p (g,true)))
    (site : (e : Occupied (allCounts g frozen)) → Bool → Fin (allCounts g frozen e.1) → Nat)
    (ranks : ∀ e b, StrictMono (site e b))
    (between : ∀ e f b c i j, p (e,b) < p (f,c) → site e b i < site f c j)
    {A : Type} (oldLetter newLetter : Nat → A) (wc : A → A → Prop)
    (oldLegal : ∀ x y, T.edge x y → wc (oldLetter x) (oldLetter y))
    (carries : ∀ e b k, newLetter (site e b k) = oldLetter (p (e,b)))
    (dot : Nat → Prop) (unpaired : ∀ x, dot x → ∀ y, ¬ target.edge x y)
    (picked : (Arm × Column) ⊕ X) (oldPresent : 0 < allCounts oldG frozen picked)
    (marked : ∀ (e : Occupied (allCounts g frozen)) (k : Fin (allCounts g frozen e.1)),
      e.1 = picked → dot (site e false k) ∨ dot (site e true k.rev)) :
    ∃ (M : Folding) (pairs : Finset (Nat × Nat)),
      (∀ x y, (x,y) ∈ pairs ↔ x < y ∧ M.edge x y) ∧
      (∀ x y, M.edge x y → wc (newLetter x) (newLetter y)) ∧
      (pairs.card : Int) - ((∑ i, height i) + 21) = (∑ i, delta i) - F + q - 21 ∧
      ∃ x y, M.edge x y ∧ dot x ∧ ¬ target.edge x y := by
  let m := allCounts g frozen
  let u := occupiedCount m
  obtain ⟨M,drawn,pairs,card,actual⟩ := expand_template T p distinct order chord u site ranks between
  have count : pairs.card = ∑ e, m e := card.trans (sum_occupied m)
  have score := physical_score g frozen rowCore rod height delta F q hfixed hrod hrows
  have present := (same_positive_groups frozen oldSupp supp picked).mp oldPresent
  let e : Occupied m := ⟨picked,present⟩
  refine ⟨M,pairs,actual,?_,?_,?_⟩
  · intro x y edge
    obtain ⟨v, ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := (drawn x y).mp edge
    · rw [carries,carries]
      exact oldLegal _ _ (chord v.1)
    · rw [carries,carries]
      exact oldLegal _ _ (T.symm (chord v.1))
  · rw [count]
    exact score
  · exact distinct_of_dot_group u _ _ M target drawn dot unpaired e present (fun k => marked e k rfl)

end RNATransfer
#print axioms RNATransfer.group_counts_of_allocation
#print axioms RNATransfer.score_surplus
#print axioms RNATransfer.expand_template
#print axioms RNATransfer.transferred_arm_sites
#print axioms RNATransfer.physical_score
#print axioms RNATransfer.distinct_of_dot_group
#print axioms RNATransfer.realize_scored_competitor
