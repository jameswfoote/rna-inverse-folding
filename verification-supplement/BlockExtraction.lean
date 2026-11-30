import TransferBridge

/-! Extracting the block-pair support, physical representatives, row
incidences, score and core budget from a matching on a finite word. -/
namespace RNATransfer.Extraction
open RNA.Geometry

abbrev Pair (n : Nat) := Fin n × Fin n

noncomputable def pairs (M : Folding) (n : Nat) : Finset (Pair n) := by
  classical exact Finset.univ.filter fun e => e.1 < e.2 ∧ M.edge e.1.val e.2.val

@[simp] theorem mem_pairs (M : Folding) {n : Nat} (e : Pair n) :
    e ∈ pairs M n ↔ e.1 < e.2 ∧ M.edge e.1.val e.2.val := by
  classical simp [pairs]

def endpoint {n : Nat} (e : Pair n) (b : Bool) := if b then e.2 else e.1

theorem endpoint_unique {M : Folding} {n : Nat} {e f : Pair n} (he : e ∈ pairs M n)
    (hf : f ∈ pairs M n) {b c : Bool} (eq : endpoint e b = endpoint f c) : e = f ∧ b = c := by
  obtain ⟨el, eh⟩ := (mem_pairs ..).mp he
  obtain ⟨fl, fh⟩ := (mem_pairs ..).mp hf
  cases b <;> cases c <;> simp only [endpoint, Bool.false_eq_true, ↓reduceIte] at eq
  · have hh : e.2.val = f.2.val := M.uniquePartner eh (eq.symm ▸ fh)
    exact ⟨Prod.ext eq (Fin.ext hh),rfl⟩
  · have hh : e.2.val = f.1.val := M.uniquePartner eh (eq.symm ▸ M.symm fh)
    change e.1.val < e.2.val at el
    change f.1.val < f.2.val at fl
    have h' := congrArg Fin.val eq
    omega
  · have hh : e.1.val = f.2.val := M.uniquePartner (M.symm eh) (eq.symm ▸ fh)
    change e.1.val < e.2.val at el
    change f.1.val < f.2.val at fl
    have h' := congrArg Fin.val eq
    omega
  · have hh : e.1.val = f.1.val := M.uniquePartner (M.symm eh) (eq.symm ▸ M.symm fh)
    exact ⟨Prod.ext (Fin.ext hh) eq,rfl⟩

def countGroup {n : Nat} {G : Type} [DecidableEq G] (s : Finset (Pair n)) (key : Pair n → G)
    (g : G) := (s.filter fun e => key e = g).card

/-- An occupied group has a representative whose two old endpoint labels
meet exactly the template hypotheses of TransferBridge.expand_template. -/
theorem template_from_matching {G : Type} [DecidableEq G] (M : Folding) (n : Nat) (key : Pair n → G) :
    let count := countGroup (pairs M n) key
    ∃ p : Occupied count × Bool → Nat,
      Function.Injective p ∧ (∀ g, p (g,false) < p (g,true)) ∧
      (∀ g, M.edge (p (g,false)) (p (g,true))) ∧
      ∀ g, ∃ e ∈ pairs M n, key e = g.1 ∧ p (g,false) = e.1.val ∧ p (g,true) = e.2.val := by
  classical
  let count := countGroup (pairs M n) key
  have existsRep (g : Occupied count) : ∃ e ∈ pairs M n, key e = g.1 := by
    obtain ⟨e,he⟩ := Finset.card_pos.mp g.2
    exact ⟨e,Finset.mem_filter.mp he⟩
  choose rep inside group using existsRep
  let p (z : Occupied count × Bool) := (endpoint (rep z.1) z.2).val
  refine ⟨p, ?_, fun g => ((mem_pairs ..).mp (inside g)).1,
    fun g => ((mem_pairs ..).mp (inside g)).2, fun g => ⟨rep g,inside g,group g,rfl,rfl⟩⟩
  rintro ⟨g,b⟩ ⟨h,c⟩ eq
  obtain ⟨repEq,bc⟩ := endpoint_unique (inside g) (inside h) (Fin.ext eq)
  have eqG : g.1 = h.1 := (group g).symm.trans ((congrArg key repEq).trans (group h))
  exact Prod.ext (Subtype.ext eqG) bc

/-- The two endpoints may be in either backbone order. The original site
coordinates are retained in the finite set of ordered pairs. -/
inductive Block where
  | row (i : Arm)
  | col (j : Column)
  | core (s : Fin 57)
deriving DecidableEq

inductive Kind where
  | rr (a b : Arm)
  | rc (i : Arm) (j : Column)
  | rs (i : Arm)
  | cs (j : Column)
  | cc
  | ss
deriving DecidableEq

def kind : Block → Block → Kind
  | .row a,.row b => .rr a b
  | .row a,.col b | .col b,.row a => .rc a b
  | .row a,.core _ | .core _,.row a => .rs a
  | .core _,.col b | .col b,.core _ => .cs b
  | .col _,.col _ => .cc
  | .core _,.core _ => .ss

def rowInc (k : Kind) (i : Arm) : Nat :=
  match k with
  | .rr a b => (if a=i then 1 else 0) + (if b=i then 1 else 0)
  | .rc a _ | .rs a => if a=i then 1 else 0
  | _ => 0

def cell (k : Kind) (i : Arm) (j : Column) : Nat :=
  match k with
  | .rc a b => if a=i then (if b=j then 1 else 0) else 0
  | _ => 0

def rowCore (k : Kind) (i : Arm) : Nat :=
  match k with
  | .rs a => if a=i then 1 else 0
  | _ => 0

def colCore (k : Kind) (j : Column) : Nat :=
  match k with
  | .cs b => if b=j then 1 else 0
  | _ => 0

def rod (k : Kind) (i : Arm) : Nat :=
  match k with
  | .rr a b => (if a=i then 1 else 0) + (if b=i then 1 else 0)
  | _ => 0

def FF : Kind → Nat | .rr _ _ => 1 | _ => 0
def Q : Kind → Nat | .cs _ | .cc | .ss => 1 | _ => 0

theorem per_site_row (l r : Block) (i : Arm) :
    rowInc (kind l r) i = (if l = .row i then 1 else 0) + (if r = .row i then 1 else 0) := by
  cases l <;> cases r <;> simp [kind,rowInc]

theorem per_pair (k : Kind) (i : Arm) :
    (∑ j, cell k i j) + rowCore k i + rod k i = rowInc k i := by
  cases k with
  | rc a b => by_cases eq : a = i <;> simp [eq,cell,rowCore,rod,rowInc,Finset.sum_ite_eq]
  | _ => simp [cell,rowCore,rod,rowInc]

theorem rod_double (k : Kind) : (∑ i, rod k i) = 2 * FF k := by
  cases k <;> simp [FF,rod,Finset.sum_add_distrib,Finset.sum_ite_eq]

theorem pair_score (k : Kind) : (∑ i, rowInc k i) + Q k = 1 + FF k := by
  cases k <;> simp [FF,Q,rowInc,Finset.sum_add_distrib,Finset.sum_ite_eq]

/-- All sums range over actual pairs in the finite matching. These conclusions
express exact row occupancy, double counting of row--row pairs, and the total
number of chords in terms of occupancy, F and q. -/
theorem matching_counts (M : Folding) (n : Nat) (block : Fin n → Block) :
    let s := pairs M n
    let k := fun e : Pair n => kind (block e.1) (block e.2)
    (∀ i, (∑ j, ∑ e ∈ s, cell (k e) i j) + (∑ e ∈ s, rowCore (k e) i) +
      (∑ e ∈ s, rod (k e) i) = ∑ e ∈ s, rowInc (k e) i) ∧
    (∑ i, ∑ e ∈ s, rod (k e) i) = 2 * (∑ e ∈ s, FF (k e)) ∧
    (∑ i, ∑ e ∈ s, rowInc (k e) i) + (∑ e ∈ s, Q (k e)) =
      s.card + (∑ e ∈ s, FF (k e)) := by
  dsimp only
  let s := pairs M n
  let k := fun e : Pair n => kind (block e.1) (block e.2)
  constructor
  · intro i
    rw [Finset.sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun e _ => per_pair (k e) i
  constructor
  · rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun e _ => rod_double (k e)
  · rw [Finset.sum_comm, ← Finset.sum_add_distrib]
    have same := Finset.sum_congr (s₁ := s) rfl (fun e _ => pair_score (k e))
    simpa [Finset.sum_add_distrib] using same

def coreId : Block → Option (Fin 57) | .core k => some k | _ => none

def coreSide (a b : Block) : Option (Bool × Fin 57) :=
  match coreId a with
  | some k => some (false,k)
  | none => (coreId b).map (fun k => (true,k))

theorem core_side_sound {a b : Block} {side : Bool} {i : Fin 57} (h : coreSide a b = some (side,i)) :
    (if side then b else a) = .core i := by
  cases a <;> cases b <;> simp [coreSide,coreId] at h <;> obtain ⟨rfl,rfl⟩ := h <;> rfl

theorem per_core (a b : Block) :
    (∑ i, rowCore (kind a b) i) ≤ (if (coreSide a b).isSome then 1 else 0) ∧
    (∑ j, colCore (kind a b) j) ≤ (if (coreSide a b).isSome then 1 else 0) ∧
    (kind a b ≠ .cc → Q (kind a b) ≤ (if (coreSide a b).isSome then 1 else 0)) := by
  cases a <;> cases b <;> simp [coreSide,coreId,kind,rowCore,colCore,Q,Finset.sum_ite_eq]

/-- Choose a core endpoint of every touching pair. Two pairs assigned the same
core label share a physical endpoint, since each core label occurs at most
once. Matching uniqueness makes this assignment injective. -/
theorem core_budget (M : Folding) (n : Nat) (block : Fin n → Block)
    (single : ∀ x y k, block x = .core k → block y = .core k → x = y) :
    let s := pairs M n
    let side := fun e : Pair n => coreSide (block e.1) (block e.2)
    (s.filter (fun e => (side e).isSome)).card ≤ 57 := by
  classical
  let s := pairs M n
  let side := fun e : Pair n => coreSide (block e.1) (block e.2)
  let touched := s.filter (fun e => (side e).isSome)
  have hsome (e : ↥touched) : (side e.1).isSome := (Finset.mem_filter.mp e.2).2
  let chosen (e : ↥touched) := (side e.1).get (hsome e)
  have ch (e : ↥touched) : block (endpoint e.1 (chosen e).1) = .core (chosen e).2 := by
    have h := Option.some_get (hsome e)
    have h' : side e.1 = some ((chosen e).1, (chosen e).2) := h.symm
    cases hb : (chosen e).1 <;> simpa [endpoint,hb] using core_side_sound h'
  have inj : Function.Injective (fun e : ↥touched => (chosen e).2) := by
    intro e f eq
    have same := single _ _ _ (ch e) ((ch f).trans (congrArg Block.core eq.symm))
    have h := endpoint_unique (Finset.mem_filter.mp e.2).1 (Finset.mem_filter.mp f.2).1 same
    exact Subtype.ext h.1
  change touched.card ≤ 57
  simpa only [Fintype.card_coe, Fintype.card_fin] using Fintype.card_le_of_injective _ inj

theorem core_count_bounds (M : Folding) (n : Nat) (block : Fin n → Block)
    (single : ∀ x y k, block x = .core k → block y = .core k → x = y)
    (noColCol : ∀ e ∈ pairs M n, kind (block e.1) (block e.2) ≠ .cc) :
    let s := pairs M n
    let k := fun e : Pair n => kind (block e.1) (block e.2)
    (∑ i, ∑ e ∈ s, rowCore (k e) i) ≤ 57 ∧
    (∑ j, ∑ e ∈ s, colCore (k e) j) ≤ 57 ∧ (∑ e ∈ s, Q (k e)) ≤ 57 := by
  let s := pairs M n
  let side := fun e : Pair n => coreSide (block e.1) (block e.2)
  have bound : (∑ e ∈ s, if (side e).isSome then 1 else 0 : Nat) ≤ 57 := by
    rw [Finset.sum_boole]
    exact core_budget M n block single
  dsimp only
  constructor
  · rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun e _ => (per_core (block e.1) (block e.2)).1).trans bound
  constructor
  · rw [Finset.sum_comm]
    exact (Finset.sum_le_sum fun e _ => (per_core (block e.1) (block e.2)).2.1).trans bound
  · exact (Finset.sum_le_sum fun e he => (per_core (block e.1) (block e.2)).2.2 (noColCol e he)).trans bound

/-- Recover the source integral allocation from the actual block-pair counts
after reserving one contact on every occupied row--column edge. A column can
have unused slots. -/
theorem source_allocation (g : Arm → Column → Nat) (cap : Column → Nat)
    (capacity : ∀ j, (∑ i, (g i j - 1)) ≤ cap j) :
    Allocation (fun i => ∑ j, (g i j - 1)) cap
      (fun i => Finset.univ.filter (fun j => 0 < g i j)) := by
  classical
  let support (i : Arm) := Finset.univ.filter (fun j => 0 < g i j)
  apply (allocation_iff ..).mpr
  intro s
  let n := s.biUnion support
  have row (i : Arm) (hi : i ∈ s) : (∑ j ∈ n, (g i j - 1)) = ∑ j, (g i j - 1) := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j _ hout
    by_cases h : 0 < g i j
    · exact False.elim (hout (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩))
    · omega
  calc
    (∑ i ∈ s, ∑ j, (g i j - 1)) = ∑ i ∈ s, ∑ j ∈ n, (g i j - 1) :=
      Finset.sum_congr rfl fun i hi => (row i hi).symm
    _ = ∑ j ∈ n, ∑ i ∈ s, (g i j - 1) := Finset.sum_comm
    _ ≤ ∑ j ∈ n, cap j := Finset.sum_le_sum fun j _ =>
      (Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)).trans (capacity j)

end RNATransfer.Extraction
#print axioms RNATransfer.Extraction.matching_counts
#print axioms RNATransfer.Extraction.template_from_matching
#print axioms RNATransfer.Extraction.core_count_bounds
#print axioms RNATransfer.Extraction.source_allocation
