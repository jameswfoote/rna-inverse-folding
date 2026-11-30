import Mathlib.Tactic

/-! Saturation by finite matching exchange. The outside strands can have
arbitrary Watson–Crick labels, modelled by an arbitrary compatibility relation. -/
namespace WCSaturation

abbrev Arc := ℕ × ℕ

/-- Two oriented chords are vertex-disjoint and do not alternate. -/
def Fits (e f : Arc) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2 ∧
  ¬ (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2) ∧
  ¬ (f.1 < e.1 ∧ e.1 < f.2 ∧ f.2 < e.2)

def Valid (wc : ℕ → ℕ → Prop) (S : Finset Arc) : Prop :=
  (∀ e ∈ S, e.1 < e.2 ∧ wc e.1 e.2) ∧
  (∀ e ∈ S, ∀ f ∈ S, e ≠ f → Fits e f)

def InRuns (a b K : ℕ) (e : Arc) : Prop :=
  a ≤ e.1 ∧ e.1 < a+K ∧ b ≤ e.2 ∧ e.2 < b+K

def Outside (a b K x : ℕ) : Prop := (x < a ∨ a+K ≤ x) ∧ (x < b ∨ b+K ≤ x)

def centralArc (a b K i : ℕ) : Arc := (a+i,b+(K-1-i))

def central (a b K : ℕ) : Finset Arc := (Finset.range K).image (centralArc a b K)

theorem fits_symm {e f : Arc} (h : Fits e f) : Fits f e := by
  unfold Fits at *
  omega

/-- An outside chord that coexists with a single central contact coexists
with every contact between these two consecutive runs. -/
theorem uniform_crossing {a b K : ℕ} {c d e : Arc} (hc : InRuns a b K c)
    (hd : InRuns a b K d) (outsideL : Outside a b K e.1)
    (outsideR : Outside a b K e.2) (anchor : Fits e c) : Fits e d := by
  unfold InRuns Outside Fits at *
  omega

theorem canonical_coordinates {a b K i : ℕ} (hi : i < K) :
    InRuns a b K (centralArc a b K i) := by
  unfold InRuns centralArc
  dsimp only
  omega

theorem canonical_card (a b K : ℕ) : (central a b K).card = K := by
  have hinj : Function.Injective (centralArc a b K) := by
    intro i j h
    have heq := congrArg Prod.fst h
    dsimp [centralArc] at heq
    omega
  simpa [central] using Finset.card_image_of_injective (Finset.range K) hinj

theorem canonical_valid {wc : ℕ → ℕ → Prop} {a b K : ℕ}
    (separate : a+K ≤ b) (compatible : ∀ e, InRuns a b K e → wc e.1 e.2) :
    Valid wc (central a b K) := by
  constructor
  · intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    have h := canonical_coordinates (a:=a) (b:=b) (Finset.mem_range.mp hi)
    refine ⟨?_,compatible _ h⟩
    unfold InRuns at h
    omega
  · intro e he f hf hne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    have hij : i ≠ j := by rintro rfl; exact hne rfl
    unfold Fits centralArc
    dsimp only
    omega

/-- Replacing all contacts meeting the sentinel by the K intended contacts
is a valid competitor once every outside chord avoids the runs and there is
one existing central contact. Its cardinality is exactly |outside|+K. -/
theorem central_exchange {wc : ℕ → ℕ → Prop} {a b K : ℕ}
    {old out : Finset Arc} (separate : a+K ≤ b)
    (compatible : ∀ e, InRuns a b K e → wc e.1 e.2)
    (good : Valid wc old) (kept : out ⊆ old)
    (avoid : ∀ e ∈ out, Outside a b K e.1 ∧ Outside a b K e.2)
    (alive : ∃ e ∈ old, InRuns a b K e) :
    Valid wc (out ∪ central a b K) ∧ (out ∪ central a b K).card = out.card+K := by
  have cg := canonical_valid separate compatible
  have inRuns : ∀ e ∈ central a b K, InRuns a b K e := by
    intro e he
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    exact canonical_coordinates (Finset.mem_range.mp hi)
  have differ : ∀ e ∈ out, ∀ c, InRuns a b K c → e ≠ c := by
    intro e he c hc h
    subst c
    have h' := (avoid e he).1
    unfold Outside at h'
    unfold InRuns at hc
    omega
  obtain ⟨z,hz,hzc⟩ := alive
  have joint : ∀ e ∈ out, ∀ c ∈ central a b K, Fits e c := by
    intro e he c hc
    have ok := good.2 e (kept he) z hz (differ e he z hzc)
    exact uniform_crossing hzc (inRuns c hc) (avoid e he).1 (avoid e he).2 ok
  constructor
  · constructor
    · intro e he
      rcases Finset.mem_union.mp he with h|h
      · exact good.1 e (kept h)
      · exact cg.1 e h
    · intro e he f hf hne
      rcases Finset.mem_union.mp he with h|h <;> rcases Finset.mem_union.mp hf with g|g
      · exact good.2 e (kept h) f (kept g) hne
      · exact joint e h f g
      · exact fits_symm (joint f g e h)
      · exact cg.2 e h f g hne
  · have disj : Disjoint out (central a b K) := by
      refine Finset.disjoint_left.mpr ?_
      intro e he h
      exact differ e he e (inRuns e h) rfl
    rw [Finset.card_union_of_disjoint disj, canonical_card]


/-- Isolation and existence of a contact force every intended pair in an optimum.
The projected first endpoints form a finite injection and hence fill the run.
The induced map to reversed return ranks is increasing, hence the identity. -/
theorem forced_central {wc : ℕ → ℕ → Prop} {a b K : ℕ}
    {old out : Finset Arc} (separate : a+K ≤ b)
    (compatible : ∀ e, InRuns a b K e → wc e.1 e.2)
    (good : Valid wc old) (kept : out ⊆ old)
    (avoid : ∀ e ∈ out, Outside a b K e.1 ∧ Outside a b K e.2)
    (classified : ∀ e ∈ old, e ∈ out ∨ InRuns a b K e)
    (alive : ∃ e ∈ old, InRuns a b K e)
    (optimal : ∀ S, Valid wc S → S.card ≤ old.card) : central a b K ⊆ old := by
  classical
  obtain ⟨good',card'⟩ := central_exchange separate compatible good kept avoid alive
  have lower := optimal _ good'
  rw [card'] at lower
  let touched := old \ out
  have decomp : touched.card + out.card = old.card := Finset.card_sdiff_add_card_eq_card kept
  have inside : ∀ e ∈ touched, InRuns a b K e := by
    intro e he
    obtain ⟨ho,hn⟩ := Finset.mem_sdiff.mp he
    exact (classified e ho).resolve_left hn
  let left := fun e : Arc => e.1-a
  have leftInj : Set.InjOn left touched := by
    intro e he f hf h
    by_contra hne
    have fit := good.2 e (Finset.mem_sdiff.mp he).1 f (Finset.mem_sdiff.mp hf).1 hne
    have ce := inside e he
    have cf := inside f hf
    unfold InRuns at ce cf
    dsimp [left] at h
    unfold Fits at fit
    omega
  have rangeSub : touched.image left ⊆ Finset.range K := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hi
    have h := inside e he
    apply Finset.mem_range.mpr
    dsimp [left]
    unfold InRuns at h
    omega
  have allLeft : touched.image left = Finset.range K := by
    apply Finset.eq_of_subset_of_card_le rangeSub
    rw [Finset.card_range, Finset.card_image_of_injOn leftInj]
    omega
  have hit (i : Fin K) : ∃ e ∈ touched, e.1 = a+i.val := by
    have hi : i.val ∈ touched.image left := by rw [allLeft]; exact Finset.mem_range.mpr i.isLt
    obtain ⟨e,he,h⟩ := Finset.mem_image.mp hi
    have ce := inside e he
    dsimp [left] at h
    unfold InRuns at ce
    exact ⟨e,he,by omega⟩
  let P := fun i : Fin K => Classical.choose (hit i)
  have hP (i : Fin K) : P i ∈ touched ∧ (P i).1 = a+i.val := Classical.choose_spec (hit i)
  let reverseRank := fun i : Fin K => b+K-1-(P i).2
  have inRange (i : Fin K) : reverseRank i < K := by
    have ci := inside (P i) (hP i).1
    unfold InRuns at ci
    dsimp [reverseRank]
    omega
  let g := fun i : Fin K => (⟨reverseRank i,inRange i⟩ : Fin K)
  have mono : StrictMono g := by
    intro i j hij
    have hi := hP i
    have hj := hP j
    have ci := inside _ hi.1
    have cj := inside _ hj.1
    have ij : i.val < j.val := hij
    have distinct : P i ≠ P j := by
      intro eq
      have h := congrArg Prod.fst eq
      omega
    have fit := good.2 _ (Finset.mem_sdiff.mp hi.1).1 _ (Finset.mem_sdiff.mp hj.1).1 distinct
    unfold InRuns at ci cj
    unfold Fits at fit
    change reverseRank i < reverseRank j
    dsimp [reverseRank]
    omega
  intro e he
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
  let j : Fin K := ⟨i,Finset.mem_range.mp hi⟩
  have hfix : g j = j := le_antisymm mono.apply_le mono.le_apply
  have hval := congrArg Fin.val hfix
  change b+K-1-(P j).2 = i at hval
  have hj := hP j
  have cj := inside _ hj.1
  unfold InRuns at cj
  have first : (P j).1 = a+i := hj.2
  have last : (P j).2 = b+(K-1-i) := by omega
  have eq : centralArc a b K i = P j := Prod.ext first.symm last.symm
  rw [eq]
  exact (Finset.mem_sdiff.mp hj.1).1


inductive Residue where | A | U | C | G deriving DecidableEq

def Comp (x y : Residue) : Prop :=
  (x = .A ∧ y = .U) ∨ (x = .U ∧ y = .A) ∨
  (x = .C ∧ y = .G) ∨ (x = .G ∧ y = .C)

def One (a K x : ℕ) : Prop := a ≤ x ∧ x < a+K
def Shell (l r u v x : ℕ) : Prop := (l < x ∧ x < r) ∨ (u < x ∧ x < v)

def InOrder (l a K r u b v : ℕ) : Prop :=
  l < a ∧ a+K ≤ r ∧ r < u ∧ u < b ∧ b+K ≤ v

def ShellLetters (w : ℕ → Residue) (l a K r u b v : ℕ) : Prop :=
  ∀ x, Shell l r u v x →
    (w x = .A ↔ One a K x) ∧ (w x = .U ↔ One b K x)

set_option maxHeartbeats 800000 in
/-- Two flanking chords confine all sentinel contacts: their enclosed shell
has no A or U except the A and U runs. -/
theorem flanks_classify {w : ℕ → Residue} {old : Finset Arc} {l a K r u b v : ℕ}
    (ord : InOrder l a K r u b v) (letters : ShellLetters w l a K r u b v)
    (good : Valid (fun x y => Comp (w x) (w y)) old)
    (outer : (l,v) ∈ old) (inner : (r,u) ∈ old) :
    ∀ e ∈ old, (Outside a b K e.1 ∧ Outside a b K e.2) ∨ InRuns a b K e := by
  intro e he
  by_cases ho : Outside a b K e.1 ∧ Outside a b K e.2
  · exact Or.inl ho
  right
  unfold InOrder at ord
  have ne₁ : e ≠ (l,v) := by
    rintro rfl
    unfold Outside at ho
    dsimp only at ho
    omega
  have ne₂ : e ≠ (r,u) := by
    rintro rfl
    unfold Outside at ho
    dsimp only at ho
    omega
  have f₁ := good.2 _ he _ outer ne₁
  have f₂ := good.2 _ he _ inner ne₂
  obtain ⟨xy,comp⟩ := good.1 _ he
  have both : Shell l r u v e.1 ∧ Shell l r u v e.2 := by
    unfold Fits at f₁ f₂
    dsimp only at f₁ f₂
    unfold Outside at ho
    unfold Shell
    omega
  obtain ⟨a₁,u₁⟩ := letters _ both.1
  obtain ⟨a₂,u₂⟩ := letters _ both.2
  have touches : One a K e.1 ∨ One b K e.1 ∨ One a K e.2 ∨ One b K e.2 := by
    unfold Outside at ho
    unfold One
    omega
  have au : w e.1 = .A ∨ w e.1 = .U ∨ w e.2 = .A ∨ w e.2 = .U := by
    rcases touches with x|x|x|x
    · exact Or.inl (a₁.mpr x)
    · exact Or.inr (Or.inl (u₁.mpr x))
    · exact Or.inr (Or.inr (Or.inl (a₂.mpr x)))
    · exact Or.inr (Or.inr (Or.inr (u₂.mpr x)))
  rcases comp with ⟨x,y⟩|⟨x,y⟩|⟨x,y⟩|⟨x,y⟩
  · exact ⟨(a₁.mp x).1,(a₁.mp x).2,(u₂.mp y).1,(u₂.mp y).2⟩
  · have hx := u₁.mp x
    have hy := a₂.mp y
    unfold One at hx hy
    omega
  · simp [x,y] at au
  · simp [x,y] at au

noncomputable def freeForward (old : Finset Arc) (a K : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range K).filter (fun i => ∀ e ∈ old, e.1 ≠ a+i ∧ e.2 ≠ a+i)

/-- Complete local sentinel conclusion from the two specified flanking chords,
the letters actually occurring in the intervening intervals, and fewer than K
free sites in the forward A run of a maximum fold. -/
theorem flanks_force {w : ℕ → Residue} {old : Finset Arc} {n l a K r u b v : ℕ}
    (ord : InOrder l a K r u b v) (letters : ShellLetters w l a K r u b v)
    (endSite : v < n)
    (good : Valid (fun x y => x<n ∧ y<n ∧ Comp (w x) (w y)) old)
    (outer : (l,v) ∈ old) (inner : (r,u) ∈ old)
    (few : (freeForward old a K).card < K)
    (optimal : ∀ S, Valid (fun x y => x<n ∧ y<n ∧ Comp (w x) (w y)) S → S.card ≤ old.card) :
    central a b K ⊆ old := by
  classical
  let out := old.filter (fun e => Outside a b K e.1 ∧ Outside a b K e.2)
  have wcGood : Valid (fun x y => Comp (w x) (w y)) old := by
    refine ⟨?_,good.2⟩
    intro e he
    have h := good.1 e he
    exact ⟨h.1,h.2.2.2⟩
  have classified := flanks_classify ord letters wcGood outer inner
  have order := ord
  unfold InOrder at order
  apply forced_central (out:=out) (by omega) _ good (Finset.filter_subset _ _) _ _ _ optimal
  · intro e he
    unfold InRuns at he
    have s₁ : Shell l r u v e.1 := Or.inl ⟨by omega,by omega⟩
    have s₂ : Shell l r u v e.2 := Or.inr ⟨by omega,by omega⟩
    exact ⟨by omega, by omega, Or.inl ⟨(letters _ s₁).1.mpr ⟨he.1,he.2.1⟩, (letters _ s₂).2.mpr he.2.2⟩⟩
  · intro e he
    exact (Finset.mem_filter.mp he).2
  · intro e he
    exact (classified _ he).imp_left (fun h => Finset.mem_filter.mpr ⟨he,h⟩)
  · by_contra absent
    have avoid (e) (he : e ∈ old) : Outside a b K e.1 ∧ Outside a b K e.2 :=
      (classified e he).resolve_right (fun h => absent ⟨e,he,h⟩)
    have eq : freeForward old a K = Finset.range K := by
      ext i
      simp only [freeForward,Finset.mem_filter]
      constructor
      · exact And.left
      · intro hi
        have h := Finset.mem_range.mp hi
        refine ⟨hi,?_⟩
        intro e he
        obtain ⟨x,y⟩ := avoid e he
        unfold Outside at x y
        omega
    rw [eq, Finset.card_range] at few
    omega

#print axioms forced_central
#print axioms flanks_force

end WCSaturation
