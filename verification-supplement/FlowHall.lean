import Flow
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Integral flow via the finite marriage theorem, and its transfer between
two arm-length instances. A unit of row demand is assigned to its own legal
column slot. Summing the slot assignments on each edge yields an integer flow. -/
namespace RNATransfer

abbrev Slots {R : Type*} (d : R → Nat) := (i : R) × Fin (d i)

def slotsOf {R : Type*} (d : R → Nat) (s : Finset R) : Finset (Slots d) :=
  s.sigma fun i => (Finset.univ : Finset (Fin (d i)))

@[simp] theorem mem_slotsOf {R : Type*} (d : R → Nat) (s : Finset R)
    (v : Slots d) : v ∈ slotsOf d s ↔ v.1 ∈ s := by
  simp [slotsOf]

@[simp] theorem card_slotsOf {R : Type*} (d : R → Nat) (s : Finset R) :
    (slotsOf d s).card = ∑ i ∈ s, d i := by
  simp [slotsOf, Finset.card_sigma]

def Allocation {R C : Type*} (d : R → Nat) (c : C → Nat) (edges : R → Finset C) : Prop :=
  ∃ f : Slots d → Slots c, Function.Injective f ∧ ∀ v, (f v).1 ∈ edges v.1

theorem allocation_iff {R C : Type*} [Fintype R] [DecidableEq R] [DecidableEq C]
    (d : R → Nat) (c : C → Nat) (edges : R → Finset C) :
    Allocation d c edges ↔
      ∀ s : Finset R, (∑ i ∈ s, d i) ≤ ∑ j ∈ s.biUnion edges, c j := by
  classical
  constructor
  · rintro ⟨f, hinj, hlegal⟩ s
    have sub : (slotsOf d s).image f ⊆ slotsOf c (s.biUnion edges) := by
      intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
      exact (mem_slotsOf ..).mpr (Finset.mem_biUnion.mpr
        ⟨u.1, (mem_slotsOf ..).mp hu, hlegal u⟩)
    simpa [Finset.card_image_of_injective _ hinj] using Finset.card_le_card sub
  · intro h
    let nbr (u : Slots d) := slotsOf c (edges u.1)
    have hcut (s : Finset (Slots d)) : s.card ≤ (s.biUnion nbr).card := by
      let rows := s.image Sigma.fst
      have sub : s ⊆ slotsOf d rows := by
        intro u hu
        exact (mem_slotsOf ..).mpr (Finset.mem_image_of_mem _ hu)
      have unionEq : slotsOf c (rows.biUnion edges) = s.biUnion nbr := by
        ext v
        constructor
        · intro hv
          obtain ⟨i, hi, hij⟩ := Finset.mem_biUnion.mp ((mem_slotsOf ..).mp hv)
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hi
          exact Finset.mem_biUnion.mpr ⟨u, hu, (mem_slotsOf ..).mpr hij⟩
        · intro hv
          obtain ⟨u, hu, hij⟩ := Finset.mem_biUnion.mp hv
          exact (mem_slotsOf ..).mpr (Finset.mem_biUnion.mpr
            ⟨u.1, Finset.mem_image_of_mem _ hu, (mem_slotsOf ..).mp hij⟩)
      calc
        s.card ≤ (slotsOf d rows).card := Finset.card_le_card sub
        _ = ∑ i ∈ rows, d i := card_slotsOf ..
        _ ≤ ∑ j ∈ rows.biUnion edges, c j := h rows
        _ = (slotsOf c (rows.biUnion edges)).card := (card_slotsOf ..).symm
        _ = (s.biUnion nbr).card := congrArg Finset.card unionEq
    obtain ⟨f, hinj, hlegal⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' nbr).mp hcut
    exact ⟨f, hinj, fun u => (mem_slotsOf ..).mp (hlegal u)⟩

abbrev Arm := Fin 3
abbrev Column := Arm ⊕ Arm

def maskFor (s : Finset Arm) : Mask :=
  if 0 ∈ s then
    if 1 ∈ s then (if 2 ∈ s then .xyz else .xy) else (if 2 ∈ s then .xz else .x)
  else
    if 1 ∈ s then (if 2 ∈ s then .yz else .y) else (if 2 ∈ s then .z else .none)

def armHeight (a b c : Int) (i : Arm) : Int :=
  (if 0 = i then a else 0) + (if 1 = i then b else 0) + (if 2 = i then c else 0)

theorem sum_heights (a b c : Int) (s : Finset Arm) :
    (∑ i ∈ s, armHeight a b c i) = sum a b c (maskFor s) := by
  simp only [armHeight, Finset.sum_add_distrib, Finset.sum_ite_eq]
  by_cases h0 : 0 ∈ s <;> by_cases h1 : 1 ∈ s <;> by_cases h2 : 2 ∈ s <;>
    simp [maskFor, sum, h0, h1, h2]

def columnHeight (a b c t : Int) : Column → Int := Sum.elim (armHeight a b c) (fun _ => t)

theorem sum_columns (a b c t : Int) (s : Finset Column) :
    (∑ j ∈ s, columnHeight a b c t j) =
    sum a b c (maskFor s.toLeft) + s.toRight.card * t := by
  rw [Finset.sum_sum_eq_sum_toLeft_add_sum_toRight]
  simp [columnHeight, sum_heights]

def cutOffset (r : Arm → Int) (q : Column → Int) (s : Finset Arm) (n : Finset Column) : Int :=
  (∑ j ∈ n, q j) - ∑ i ∈ s, r i

theorem expand_cut (a b c t : Int) (d : Arm → Nat) (cap : Column → Nat)
    (r : Arm → Int) (q : Column → Int)
    (hdr : ∀ i, (d i : Int) = armHeight a b c i + r i)
    (hcc : ∀ j, (cap j : Int) = columnHeight a b c t j + q j)
    (s : Finset Arm) (n : Finset Column) :
    ((∑ i ∈ s, d i) ≤ ∑ j ∈ n, cap j) ↔
      sum a b c (maskFor s) - sum a b c (maskFor n.toLeft) - n.toRight.card*t ≤
        cutOffset r q s n := by
  have hd : ((∑ i ∈ s, d i : Nat) : Int) = sum a b c (maskFor s) + ∑ i ∈ s, r i := by
    simp only [Nat.cast_sum, hdr, Finset.sum_add_distrib, sum_heights]
  have hc : ((∑ j ∈ n, cap j : Nat) : Int) =
      sum a b c (maskFor n.toLeft) + n.toRight.card*t + ∑ j ∈ n, q j := by
    simp only [Nat.cast_sum, hcc, Finset.sum_add_distrib, sum_columns]
  unfold cutOffset
  omega

/-- Transfer of a genuine integral allocation on any fixed support of three
rows and six columns. The source and destination offsets are the same for
each row and each column. They encode the core, rod contacts, excesses and
reserved positive edges. -/
theorem allocation_transfer (a b c t : Int)
    (edges : Arm → Finset Column) (r : Arm → Int) (q : Column → Int)
    (oldD newD : Arm → Nat) (oldCap newCap : Column → Nat)
    (hoR : ∀ i, (oldD i : Int) = armHeight a b c i + r i)
    (hoC : ∀ j, (oldCap j : Int) = columnHeight a b c t j + q j)
    (hnR : ∀ i, (newD i : Int) = armHeight 900 1500 2100 i + r i)
    (hnC : ∀ j, (newCap j : Int) = columnHeight 900 1500 2100 128 j + q j)
    (hoff : ∀ s : Finset Arm, -115 ≤ cutOffset r q s (s.biUnion edges) ∧
                               cutOffset r q s (s.biUnion edges) ≤ 437)
    (ht : 1 ≤ t) (ha : 10*t+1000 ≤ a) (hb : 10*t+1000 ≤ b-a)
    (hc : 10*t+1000 ≤ c-b) (htri : 10*t+1000 ≤ a+b-c)
    (source : Allocation oldD oldCap edges) : Allocation newD newCap edges := by
  apply (allocation_iff ..).mpr
  intro s
  let n := s.biUnion edges
  have oldcut := (expand_cut a b c t oldD oldCap r q hoR hoC s n).mp
    ((allocation_iff ..).mp source s)
  apply (expand_cut 900 1500 2100 128 newD newCap r q hnR hnC s n).mpr
  have hk : n.toRight.card ≤ 3 := by
    simpa [Arm] using n.toRight.card_le_univ
  apply cut_transfer a b c t n.toRight.card _ (maskFor s) (maskFor n.toLeft)
    ht (by omega) (by omega) ha hb hc htri (hoff s).1 (hoff s).2 oldcut

def mark (edges : Arm → Finset Column) (i : Arm) (j : Column) : Int :=
  if j ∈ edges i then 1 else 0

def rowReserved (edges : Arm → Finset Column) (i : Arm) : Int := ∑ j, mark edges i j

def colReserved (edges : Arm → Finset Column) (j : Column) : Int := ∑ i, mark edges i j

theorem mark_bounds (edges : Arm → Finset Column) (i : Arm) (j : Column) :
    0 ≤ mark edges i j ∧ mark edges i j ≤ 1 := by
  unfold mark
  split <;> omega

theorem reservations (edges : Arm → Finset Column) (s : Finset Arm) :
    let n := s.biUnion edges
    let r := ∑ i ∈ s, rowReserved edges i
    let q := ∑ j ∈ n, colReserved edges j
    0 ≤ q - r ∧ q - r ≤ 18 := by
  let n := s.biUnion edges
  change 0 ≤ (∑ j ∈ n, colReserved edges j) - (∑ i ∈ s, rowReserved edges i) ∧ _
  have hrow (i : Arm) (hi : i ∈ s) : (∑ j ∈ n, mark edges i j) = rowReserved edges i := by
    apply Finset.sum_subset (Finset.subset_univ n)
    intro j _ hj
    have hout : j ∉ edges i := fun hj' => hj (Finset.mem_biUnion.mpr ⟨i, hi, hj'⟩)
    simp [mark, hout]
  have hle : (∑ i ∈ s, rowReserved edges i) ≤ ∑ j ∈ n, colReserved edges j := by
    calc
      (∑ i ∈ s, rowReserved edges i) = ∑ i ∈ s, ∑ j ∈ n, mark edges i j :=
        Finset.sum_congr rfl fun i hi => (hrow i hi).symm
      _ ≤ ∑ i, ∑ j ∈ n, mark edges i j :=
        Finset.sum_le_univ_sum_of_nonneg (fun i => Finset.sum_nonneg fun j _ => (mark_bounds edges i j).1)
      _ = ∑ j ∈ n, colReserved edges j := Finset.sum_comm
  have hrow0 : 0 ≤ ∑ i ∈ s, rowReserved edges i :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (mark_bounds edges i j).1
  have hcap : ∀ j, colReserved edges j ≤ 3 := by
    intro j
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset Arm))
      (g := fun _ => (1 : Int)) (fun i _ => (mark_bounds edges i j).2)
    simpa [colReserved, Arm] using h
  have hcapN := Finset.sum_le_sum (s := n) (g := fun _ => (3 : Int)) (fun j _ => hcap j)
  have hcard : n.card ≤ 6 := by simpa [Column, Arm] using n.card_le_univ
  simp only [Finset.sum_const, nsmul_eq_mul] at hcapN
  change _ ∧ (∑ j ∈ n, colReserved edges j) - (∑ i ∈ s, rowReserved edges i) ≤ 18
  omega

def frozenRow (edges : Arm → Finset Column) (delta core rod : Arm → Int) (i : Arm) : Int :=
  delta i - core i - rod i - rowReserved edges i

def frozenCol (edges : Arm → Finset Column) (core : Column → Int) (j : Column) : Int :=
  -core j - colReserved edges j

theorem frozen_offset_bounds (edges : Arm → Finset Column)
    (delta rowCore rod : Arm → Int) (colCore : Column → Int)
    (hr0 : ∀ i, 0 ≤ rowCore i) (hr : ∑ i, rowCore i ≤ 57)
    (hf0 : ∀ i, 0 ≤ rod i) (hf : ∑ i, rod i ≤ 152)
    (hc0 : ∀ j, 0 ≤ colCore j) (hc : ∑ j, colCore j ≤ 57)
    (hd0 : ∀ i, -76 ≤ delta i) (hd : ∑ i, max (delta i) 0 ≤ 40)
    (s : Finset Arm) :
    let U := cutOffset (frozenRow edges delta rowCore rod) (frozenCol edges colCore) s (s.biUnion edges)
    (-115 ≤ U ∧ U ≤ 437) := by
  let n := s.biUnion edges
  have bound (X : Type) [Fintype X] (v : X → Int) (S : Finset X) (hv : ∀ i, 0 ≤ v i) :
      0 ≤ ∑ i ∈ S, v i ∧ (∑ i ∈ S, v i) ≤ ∑ i, v i :=
    ⟨Finset.sum_nonneg (fun i _ => hv i), Finset.sum_le_univ_sum_of_nonneg hv⟩
  have rc := bound Arm rowCore s hr0
  have rr := bound Arm rod s hf0
  have cc := bound Column colCore n hc0
  have dh : (∑ i ∈ s, delta i) ≤ 40 :=
    (Finset.sum_le_sum fun i _ => le_max_left (delta i) 0).trans
      ((Finset.sum_le_univ_sum_of_nonneg (fun i => le_max_right (delta i) 0)).trans hd)
  have dl := Finset.sum_le_sum (s := s) (f := fun _ => (-76 : Int)) (fun i _ => hd0 i)
  have hcard : s.card ≤ 3 := by simpa [Arm] using s.card_le_univ
  simp only [Finset.sum_const, nsmul_eq_mul] at dl
  have e : 0 ≤ (∑ j ∈ n, colReserved edges j) - (∑ i ∈ s, rowReserved edges i) ∧
      (∑ j ∈ n, colReserved edges j) - (∑ i ∈ s, rowReserved edges i) ≤ 18 := reservations edges s
  change -115 ≤ cutOffset _ _ s n ∧ cutOffset _ _ s n ≤ 437
  simp only [cutOffset, frozenRow, frozenCol, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  omega

/-- Aggregate all three packing bounds and the score comparison. The
lower bound on each arm uses the same global positive-excess budget to bound
the other two arms. -/
theorem bounds_of_competition (delta rowCore rod : Arm → Int) (F q : Int)
    (hr : ∑ i, rowCore i ≤ 57) (hf : ∑ i, rod i = 2 * F)
    (hgroups : ∀ i, 2 * max (delta i) 0 ≤ 8 + rowCore i)
    (hf0 : 0 ≤ F) (hq : q ≤ 57) (hscore : 21 ≤ (∑ i, delta i) - F + q) :
    (∑ i, max (delta i) 0) ≤ 40 ∧ F ≤ 76 ∧ (∑ i, rod i) ≤ 152 ∧
      ∀ i, -76 ≤ delta i := by
  have hpack := Finset.sum_le_sum (s := (Finset.univ : Finset Arm)) (fun i _ => hgroups i)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
             Arm, Fintype.card_fin, nsmul_eq_mul] at hpack
  change 2*(∑ i : Arm, max (delta i) 0) ≤ 3*8 + (∑ i : Arm, rowCore i) at hpack
  have hpos : (∑ i, max (delta i) 0) ≤ 40 := by omega
  have hd := Finset.sum_le_sum (s := (Finset.univ : Finset Arm)) (fun i _ => le_max_left (delta i) 0)
  refine ⟨hpos, by omega, by omega, ?_⟩
  intro i
  let others := (Finset.univ : Finset Arm).erase i
  have hsum : (∑ j ∈ others, delta j) + delta i = ∑ j, delta j := by
    exact Finset.sum_erase_add _ _ (Finset.mem_univ i)
  have hrest : (∑ j ∈ others, delta j) ≤ 40 :=
    (Finset.sum_le_sum fun j _ => le_max_left (delta j) 0).trans
     ((Finset.sum_le_univ_sum_of_nonneg (fun j => le_max_right (delta j) 0)).trans hpos)
  omega

/-- Given the frozen integer contact counts of a competitive source fold
and its residual allocation, the representative has a residual allocation
with exactly the new row demands and within the new column capacities. The
output is an injection on integer demand/capacity slots on the given support.
All cut bounds and both destination nonnegativity properties are derived. -/
theorem transfer_fixed_contacts (a b c t : Int) (edges : Arm → Finset Column)
    (delta rowCore rod : Arm → Int) (colCore : Column → Int)
    (hr0 : ∀ i, 0 ≤ rowCore i) (hr : ∑ i, rowCore i ≤ 57)
    (F q : Int) (hf0 : ∀ i, 0 ≤ rod i) (hrod : ∑ i, rod i = 2 * F)
    (hc0 : ∀ j, 0 ≤ colCore j) (hc : ∑ j, colCore j ≤ 57)
    (hgroups : ∀ i, 2 * max (delta i) 0 ≤ 8 + rowCore i)
    (hF : 0 ≤ F) (hq : q ≤ 57) (hscore : 21 ≤ (∑ i, delta i) - F + q)
    (ht : 1 ≤ t) (ha : 10*t+1000 ≤ a) (hb : 10*t+1000 ≤ b-a)
    (hc' : 10*t+1000 ≤ c-b) (htri : 10*t+1000 ≤ a+b-c)
    (oldD : Arm → Nat) (oldCap : Column → Nat)
    (hoR : ∀ i, (oldD i : Int) = armHeight a b c i + frozenRow edges delta rowCore rod i)
    (hoC : ∀ j, (oldCap j : Int) = columnHeight a b c t j + frozenCol edges colCore j)
    (source : Allocation oldD oldCap edges) :
    ∃ (newD : Arm → Nat) (newCap : Column → Nat),
      (∀ i, (newD i : Int) = armHeight 900 1500 2100 i + frozenRow edges delta rowCore rod i) ∧
      (∀ j, (newCap j : Int) = columnHeight 900 1500 2100 128 j + frozenCol edges colCore j) ∧
      Allocation newD newCap edges := by
  obtain ⟨hd, _, hf, hd0⟩ := bounds_of_competition delta rowCore rod F q hr hrod hgroups hF hq hscore
  have individual (X : Type) [Fintype X] [DecidableEq X] (v : X → Int)
      (hv : ∀ x, 0 ≤ v x) (x : X) : v x ≤ ∑ y, v y := by
    simpa using (Finset.sum_le_univ_sum_of_nonneg (s := {x}) hv)
  have hheight (i : Arm) : 900 ≤ armHeight 900 1500 2100 i := by
    fin_cases i <;> decide
  have hnR (i : Arm) :
      0 ≤ armHeight 900 1500 2100 i + frozenRow edges delta rowCore rod i := by
    have hres := Finset.sum_le_sum (s := (Finset.univ : Finset Column))
      (g := fun _ => (1 : Int)) (fun j _ => (mark_bounds edges i j).2)
    have hres' : rowReserved edges i ≤ 6 := by simpa [rowReserved, Column, Arm] using hres
    have hd' := hd0 i
    have hr' := (individual Arm rowCore hr0 i).trans hr
    have hf' := (individual Arm rod hf0 i).trans hf
    have hh := hheight i
    unfold frozenRow
    omega
  have hnC (j : Column) : 0 ≤ columnHeight 900 1500 2100 128 j + frozenCol edges colCore j := by
    have hres := Finset.sum_le_sum (s := (Finset.univ : Finset Arm))
      (g := fun _ => (1 : Int)) (fun i _ => (mark_bounds edges i j).2)
    have hres' : colReserved edges j ≤ 3 := by simpa [colReserved, Arm] using hres
    have hc₁ := (individual Column colCore hc0 j).trans hc
    have hh : 128 ≤ columnHeight 900 1500 2100 128 j := by
      cases j with
      | inl i => exact (by decide : (128 : Int) ≤ 900).trans (hheight i)
      | inr i => exact le_rfl
    unfold frozenCol
    omega
  let newD (i : Arm) := (armHeight 900 1500 2100 i + frozenRow edges delta rowCore rod i).toNat
  let newCap (j : Column) := (columnHeight 900 1500 2100 128 j + frozenCol edges colCore j).toNat
  have hr' (i : Arm) : (newD i : Int) = _ := Int.toNat_of_nonneg (hnR i)
  have hc₁ (j : Column) : (newCap j : Int) = _ := Int.toNat_of_nonneg (hnC j)
  exact ⟨newD, newCap, hr', hc₁, allocation_transfer _ _ _ _ edges _ _ oldD newD oldCap newCap
    hoR hoC hr' hc₁ (frozen_offset_bounds edges delta rowCore rod colCore hr0 hr hf0 hf hc0 hc hd0 hd)
    ht ha hb hc' htri source⟩

end RNATransfer
#print axioms RNATransfer.allocation_iff
#print axioms RNATransfer.allocation_transfer
#print axioms RNATransfer.frozen_offset_bounds
#print axioms RNATransfer.transfer_fixed_contacts
