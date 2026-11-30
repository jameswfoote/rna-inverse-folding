import Geometry
import Folding
import Mathlib.Tactic

/-! Prefix height for actual Watson–Crick words and finite noncrossing folds.
Site indices are zero-based; the prefix at k ends before site k. -/
namespace RNA.Heights
open RNA.Geometry
open RNA.Folding (Base complement)

def letters (w : ℕ → Base) (s : Finset ℕ) (b : Base) := s.filter (fun i => w i = b)
def heightOn (w : ℕ → Base) (s : Finset ℕ) : ℤ :=
  (letters w s .A).card - ((letters w s .U).card : ℤ)
def prefixHeight (w : ℕ → Base) (k : ℕ) := heightOn w (Finset.range k)

noncomputable def matched (M : Folding) (w : ℕ → Base) (s : Finset ℕ) (b : Base) := by
  classical
  exact (letters w s b).filter fun i => ∃ j, M.edge i j
noncomputable def free (M : Folding) (w : ℕ → Base) (s : Finset ℕ) (b : Base) := by
  classical
  exact (letters w s b).filter fun i => ¬ ∃ j, M.edge i j

theorem split (M : Folding) (w : ℕ → Base) (s : Finset ℕ) (b : Base) :
    (matched M w s b).card + (free M w s b).card = (letters w s b).card := by
  classical
  exact Finset.filter_card_add_filter_neg_card_eq_card (s:=letters w s b) (fun i => ∃ j, M.edge i j)

theorem comp_comp (b : Base) : complement (complement b) = b := by cases b <;> rfl

/-- All matched sites of a given base inside a closed region are in bijection
with the matched sites of its complement, by using their unique partner. -/
theorem closed_pair_count {M : Folding} {w : ℕ → Base} {s : Finset ℕ}
    (wc : ∀ {i j}, M.edge i j → w i = complement (w j))
    (closed : ∀ {i j}, i ∈ s → M.edge i j → j ∈ s) (b : Base) :
    (matched M w s b).card = (matched M w s (complement b)).card := by
  classical
  let mate x := if h : ∃ y, M.edge x y then Classical.choose h else x
  have mate_eq {x y} (xy : M.edge x y) : mate x = y := by
    have h : ∃ u, M.edge x u := ⟨y,xy⟩
    simp only [mate,dif_pos h]
    exact M.uniquePartner (Classical.choose_spec h) xy
  have bound (c : Base) : (matched M w s c).card ≤ (matched M w s (complement c)).card := by
    apply Finset.card_le_card_of_injOn mate
    · intro x hx
      change x ∈ matched M w s c at hx
      obtain ⟨⟨xs,cx⟩,y,xy⟩ : (x∈s ∧ w x=c) ∧ ∃ y, M.edge x y := by
        simpa [matched,letters] using hx
      rw [mate_eq xy]
      change y ∈ matched M w s (complement c)
      have cy : w y = complement c := (wc (M.symm xy)).trans (congrArg complement cx)
      simp [matched,letters,closed xs xy,cy,show ∃ z, M.edge y z from ⟨x,M.symm xy⟩]
    · intro x hx y hy eq
      obtain ⟨_,u,xu⟩ := Finset.mem_filter.mp (show x ∈ matched M w s c from hx)
      obtain ⟨_,v,yv⟩ := Finset.mem_filter.mp (show y ∈ matched M w s c from hy)
      rw [mate_eq xu,mate_eq yv] at eq
      subst v
      exact M.uniquePartner (M.symm xu) (M.symm yv)
  exact le_antisymm (bound b) (by simpa [comp_comp] using bound (complement b))

theorem net_free {M : Folding} {w : ℕ → Base} {s : Finset ℕ}
    (wc : ∀ {i j}, M.edge i j → w i = complement (w j))
    (closed : ∀ {i j}, i ∈ s → M.edge i j → j ∈ s) :
    heightOn w s = (free M w s .A).card - ((free M w s .U).card : ℤ) := by
  have paired := closed_pair_count wc closed .A
  change (matched M w s .A).card = (matched M w s .U).card at paired
  have ha := split M w s .A
  have hu := split M w s .U
  unfold heightOn
  omega

theorem height_union (w : ℕ → Base) {s t : Finset ℕ} (apart : Disjoint s t) :
    heightOn w (s ∪ t) = heightOn w s + heightOn w t := by
  have cnt (b : Base) : (letters w (s ∪ t) b).card = (letters w s b).card+(letters w t b).card := by
    unfold letters
    rw [Finset.filter_union,Finset.card_union_of_disjoint]
    exact apart.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  unfold heightOn
  rw [cnt .A,cnt .U]
  omega

theorem prefix_delta {w : ℕ → Base} {a b : ℕ} (ab : a < b)
    (cg : w a = .C ∨ w a = .G) :
    prefixHeight w b - prefixHeight w a = heightOn w (Finset.Ioo a b) := by
  have partition : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    ext x
    simp
    omega
  have apart : Disjoint (Finset.range a) (Finset.Ico a b) := by
    refine Finset.disjoint_left.mpr ?_
    intro z h k
    have p := Finset.mem_range.mp h
    have q := (Finset.mem_Ico.mp k).1
    omega
  have equal (d : Base) (ne : w a ≠ d) : letters w (Finset.Ico a b) d =
      letters w (Finset.Ioo a b) d := by
    ext i
    simp only [letters,Finset.mem_filter,Finset.mem_Ico,Finset.mem_Ioo]
    by_cases eq : i = a
    · subst i
      simp [ne]
    · have stronger : a ≤ i ↔ a < i := by omega
      rw [stronger]
  have eq : heightOn w (Finset.Ico a b) = heightOn w (Finset.Ioo a b) := by
    unfold heightOn
    rw [equal .A (by rcases cg with h|h <;> simp [h]),equal .U (by rcases cg with h|h <;> simp [h])]
  unfold prefixHeight
  rw [partition,height_union w apart,eq]
  ring

/-- Exact signed height difference across a C/G chord, followed by both sharp
one-sided bounds and by the paper's unsigned bound for the full finite word. -/
theorem chord_imbalance {M : Folding} {w : ℕ → Base} {n a b : ℕ}
    (wc : ∀ {i j}, M.edge i j → w i = complement (w j))
    (ab : a < b) (bn : b < n) (chord : M.edge a b) (cg : w a = .C ∨ w a = .G) :
    let D := prefixHeight w b - prefixHeight w a
    let u : ℤ := (free M w (Finset.range n) .U).card
    let h : ℤ := (free M w (Finset.range n) .A).card
    D = (free M w (Finset.Ioo a b) .A).card - ((free M w (Finset.Ioo a b) .U).card : ℤ) ∧
      -u ≤ D ∧ D ≤ h ∧ |D| ≤ max h u := by
  classical
  dsimp only
  have closure {x y : ℕ} (hx : x ∈ Finset.Ioo a b) (edge : M.edge x y) : y ∈ Finset.Ioo a b :=
    Finset.mem_Ioo.mpr (inside_closed M chord edge (Finset.mem_Ioo.mp hx))
  have eq := (prefix_delta ab cg).trans (net_free wc closure)
  have bound (d : Base) : (free M w (Finset.Ioo a b) d).card ≤ (free M w (Finset.range n) d).card := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨⟨xt,dt⟩,un⟩ : (x ∈ Finset.Ioo a b ∧ w x=d) ∧ ¬∃ y, M.edge x y := by
      simpa [free,letters] using hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_trans (Finset.mem_Ioo.mp xt).2 bn),dt⟩,un⟩
  have ba := bound .A
  have bu := bound .U
  refine ⟨eq,by omega,by omega,abs_le.mpr ⟨?_,?_⟩⟩ <;> omega


def tally (xs : List Base) : ℤ := (xs.count .A : ℤ) - (xs.count .U : ℤ)

def increment : Base → ℤ
  | .A => 1
  | .U => -1
  | .C | .G => 0

theorem tally_append (l r : List Base) : tally (l++r) = tally l + tally r := by
  simp only [tally,List.count_append]
  omega

theorem tally_one (b : Base) : tally [b] = increment b := by cases b <;> decide

theorem tally_cons (b : Base) (xs : List Base) : tally (b::xs) = increment b + tally xs := by
  exact (tally_append [b] xs).trans (congrArg (·+tally xs) (tally_one b))

theorem increment_comp (b : Base) : increment (complement b) = - increment b := by
  cases b <;> decide

theorem tally_replicate (n : ℕ) (b : Base) : tally (List.replicate n b) = n*increment b := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [List.replicate_succ,tally_cons,ih]; push_cast; ring

/-- The list and finite-set prefix definitions agree for every word index. -/
theorem prefix_as_list (w : ℕ → Base) (k : ℕ) :
    prefixHeight w k = tally ((List.range k).map w) := by
  induction k with
  | zero => simp [prefixHeight,heightOn,letters,tally]
  | succ k ih =>
    have eq : Finset.range (k+1) = Finset.range k ∪ {k} := by
      ext x
      simp only [Finset.mem_range,Finset.mem_union,Finset.mem_singleton]
      omega
    have apart : Disjoint (Finset.range k) {k} := by simp
    have unit : heightOn w {k} = increment (w k) := by
      cases h : w k <;> simp [heightOn,letters,Finset.filter_singleton,h,increment]
    unfold prefixHeight at ih ⊢
    rw [eq,height_union w apart,ih,unit,List.range_succ,List.map_append]
    simp only [List.map_cons,List.map_nil,tally_append,tally_one]

/-- The closing/filler side of an arm with e+1 pairs. -/
def returnRun (c d : Base) : ℕ → List Base
  | 0 => [c]
  | e+1 => c :: d :: returnRun c d e

def signal (o d : Base) (e t : ℕ) : List Base :=
  List.replicate (e+1) o ++ List.replicate t d ++ returnRun (complement o) d e

theorem return_tally (c d : Base) (e : ℕ) :
    tally (returnRun c d e) = ((e:ℤ)+1)*increment c + (e:ℤ)*increment d := by
  induction e with
  | zero => simp [returnRun,tally_one]
  | succ e ih => rw [returnRun,tally_cons,tally_cons,ih]; push_cast; ring

/-- A complete signal arm has zero height change when its filler/terminal
letter is C or G. This covers either orientation of the A/U arm. -/
theorem signal_neutral (o d : Base) (e t : ℕ) (cg : d=.C ∨ d=.G) :
    tally (signal o d e t) = 0 := by
  have zero : increment d = 0 := by rcases cg with rfl|rfl <;> rfl
  simp only [signal,tally_append,tally_replicate,return_tally,increment_comp,zero]
  push_cast
  ring

/-- The prefix may include any number of terminal letters. Before the
global rotation its height is the incoming height plus e+1; afterwards
it is the incoming height minus e+1. -/
theorem terminal_height {w : ℕ → Base} {k e j : ℕ} {before : List Base} {o d : Base}
    (input : (List.range k).map w = before ++ List.replicate (e+1) o ++ List.replicate j d)
    (cg : d=.C ∨ d=.G) :
    prefixHeight w k = tally before + ((e:ℤ)+1)*increment o := by
  have zero : increment d = 0 := by rcases cg with rfl|rfl <;> rfl
  rw [prefix_as_list,input]
  simp [tally_append,tally_replicate,zero]

theorem ordinary_bound (xs : List Base) : |tally xs| ≤ (xs.length : ℤ) := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [tally_cons]
    have one : |increment b| ≤ 1 := by cases b <;> decide
    have tri := abs_add_le (increment b) (tally xs)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

/-- A prefix can contain between zero and K As and Us from a given
separator. All its remaining letters are C and G. -/
def guardNet (p : ℕ × ℕ) : ℤ := (p.1 : ℤ) - (p.2 : ℤ)

theorem guard_net_bound {K : ℕ} {p : ℕ × ℕ} (ha : p.1 ≤ K) (hu : p.2 ≤ K) :
    |guardNet p| ≤ (K:ℤ) := by
  apply abs_le.mpr
  unfold guardNet
  omega

theorem guard_sum_bound (parts : List (ℕ × ℕ)) (K : ℕ)
    (cap : ∀ p ∈ parts, p.1 ≤ K ∧ p.2 ≤ K) :
    |(parts.map guardNet).sum| ≤ (parts.length : ℤ)*K := by
  induction parts with
  | nil => simp
  | cons p ps ih =>
    have first := cap p (by simp)
    have hp := guard_net_bound first.1 first.2
    have ht := ih (fun x hx => cap x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact (abs_add_le _ _).trans (by omega)

/-- Once a prefix is separated into its ordinary letters, the A/U counts
from each separator, and complete neutral arms, its non-arm displacement
is at most the number of ordinary sites plus K per separator. -/
theorem assembly_offset (ordinary : List Base) (parts : List (ℕ × ℕ)) (K : ℕ)
    (cap : ∀ p ∈ parts, p.1 ≤ K ∧ p.2 ≤ K) :
    |tally ordinary + (parts.map guardNet).sum| ≤ (parts.length : ℤ)*K + ordinary.length := by
  have bounds := guard_sum_bound parts K cap
  have bord := ordinary_bound ordinary
  exact (abs_add_le _ _).trans (by omega)

#print axioms chord_imbalance
#print axioms prefix_as_list
#print axioms signal_neutral
#print axioms terminal_height
#print axioms assembly_offset
end RNA.Heights
