import Std

namespace RNA.Folding

inductive Base where | A | C | G | U deriving DecidableEq, Repr
def complement : Base → Base
  | .A => .U | .U => .A | .G => .C | .C => .G

inductive Tok where | dot | op | cl deriving DecidableEq, Repr
abbrev Site := Base × Tok

def mismatch (s : Site) (t : Tok) : Nat := if s.2 = t then 0 else 1

/-- First-site grammar on a word annotated with the proposed target tokens.
    The indices record the complete rival trace, its pairs and its mismatching sites. -/
inductive Fold : List Site → List Tok → Nat → Nat → Prop
  | empty : Fold [] [] 0 0
  | skip (s : Site) (tail : Fold w ts k d) :
      Fold (s :: w) (.dot :: ts) k (mismatch s .dot + d)
  | pair (s t : Site) (hp : s.1 = complement t.1)
      (inside : Fold a u k d) (outside : Fold b v k' d') :
      Fold (s :: (a ++ t :: b)) (.op :: (u ++ .cl :: v)) (k + k' + 1)
        (mismatch s .op + d + mismatch t .cl + d')

theorem trace_of_zero (f : Fold w ts k d) : d = 0 → ts = w.map Prod.snd := by
  induction f with
  | empty => simp
  | skip s tail ih =>
    intro h
    simp only [Nat.add_eq_zero_iff] at h
    have h₁ : s.2 = .dot := by simpa [mismatch] using h.1
    simp [ih h.2, h₁]
  | pair s t hp inside outside ih₁ ih₂ =>
    intro h
    simp only [Nat.add_eq_zero_iff] at h
    have h₁ : s.2 = .op := by simpa [mismatch] using h.1.1.1
    have h₂ : t.2 = .cl := by simpa [mismatch] using h.1.2
    simp [ih₁ h.1.1.2, ih₂ h.2, h₁, h₂]

/-- Split at a proposed partner, producing its left and right subwords. -/
def cuts {α : Type} : List α → List (List α × α × List α)
  | [] => []
  | x :: xs => ([], x, xs) :: (cuts xs).map (fun (l, y, r) => (x :: l, y, r))

theorem mem_cuts {α : Type} {l r : List α} {x : α} {w : List α} :
    (l,x,r) ∈ cuts w ↔ w = l ++ x :: r := by
  induction w generalizing l with
  | nil => simp [cuts]
  | cons y ys ih =>
    cases l with
    | nil => simp [cuts]; grind
    | cons z zs =>
      simp [cuts]
      constructor
      · rintro ⟨a,y',b, h, ⟨hy, hz⟩, hy', hb⟩
        subst_vars
        exact ⟨rfl, ih.mp h⟩
      · rintro ⟨rfl, he⟩
        exact ⟨zs,x,r, ih.mpr he, ⟨rfl,rfl⟩,rfl,rfl⟩

def largest (base : Nat) : List Nat → Nat
  | [] => base
  | x :: xs => max x (largest base xs)

theorem base_le_largest (xs : List Nat) (b : Nat) : b ≤ largest b xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

theorem mem_le_largest (h : x ∈ xs) (b : Nat) : x ≤ largest b xs := by
  induction xs with
  | nil => simp at h
  | cons y ys ih =>
    rcases List.mem_cons.mp h with e|e
    · subst x; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

theorem largest_choice (b : Nat) (xs : List Nat) :
    largest b xs = b ∨ largest b xs ∈ xs := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
    by_cases h : largest b ys ≤ y
    · right; simp [largest, Nat.max_eq_left h]
    · have e := Nat.max_eq_right (show y ≤ largest b ys by omega)
      rcases ih with h'|h'
      · left; simpa only [largest,e] using h'
      · right; exact List.mem_cons_of_mem _ (by simpa only [largest,e] using h')

/-- Fuel bounds recursion depth. With fuel at least word length this computes
    the exact optimum. Memoizing the intervals is an implementation choice. -/
def best (B : Nat) : Nat → List Site → Nat
  | 0, _ => 0
  | _+1, [] => 0
  | f+1, s :: w =>
    largest (mismatch s .dot + best B f w)
      ((cuts w).map fun (a,t,b) =>
        if s.1 = complement t.1 then
          B + mismatch s .op + best B f a + mismatch t .cl + best B f b
        else 0)

theorem score_le_best (B : Nat) (h : Fold w ts k d) :
    ∀ f, w.length ≤ f → k*B+d ≤ best B f w := by
  induction h with
  | empty =>
    intro f hf; simp
  | skip s tail ih =>
    intro f hf
    cases f with
    | zero => simp at hf
    | succ f =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hf
      have ht := ih f hf
      exact Nat.le_trans (by omega) (base_le_largest _ _)
  | @pair a u k d b v k' d' s t hp inside outside ih₁ ih₂ =>
    intro f hf
    cases f with
    | zero => simp at hf
    | succ f =>
      simp only [List.length_cons, List.length_append] at hf
      have ha := ih₁ f (by omega)
      have hb := ih₂ f (by omega)
      let val := B + mismatch s .op + best B f a + mismatch t .cl + best B f b
      have hm : (a,t,b) ∈ cuts (a ++ t :: b) := mem_cuts.mpr rfl
      let score : List Site × Site × List Site → Nat := fun (a',t',b') =>
          if s.1 = complement t'.1 then
            B + mismatch s .op + best B f a' + mismatch t' .cl + best B f b'
          else 0
      have hv : val ∈ (cuts (a ++ t :: b)).map score :=
        List.mem_map.mpr ⟨(a,t,b), hm, by simp [score,val,hp]⟩
      have hbound := mem_le_largest hv (mismatch s .dot + best B f (a ++ t :: b))
      simp only [Nat.add_mul, Nat.one_mul]
      exact Nat.le_trans (by dsimp [val]; omega) hbound

theorem free_attains (w : List Site) : ∃ ts d, Fold w ts 0 d := by
  induction w with
  | nil => exact ⟨[],0,Fold.empty⟩
  | cons s w ih =>
    obtain ⟨ts,d,h⟩ := ih
    exact ⟨_,_,Fold.skip s h⟩

theorem best_attained (B : Nat) : ∀ f (w : List Site), w.length ≤ f →
    ∃ ts k d, Fold w ts k d ∧ k*B+d = best B f w := by
  intro f
  induction f with
  | zero =>
    intro w hf
    have : w = [] := List.length_eq_zero_iff.mp (by omega)
    subst w; exact ⟨[],0,0,Fold.empty,by simp [best]⟩
  | succ f ih =>
    intro w hf
    cases w with
    | nil => exact ⟨[],0,0,Fold.empty,by simp [best]⟩
    | cons s w =>
      simp only [List.length_cons, Nat.add_le_add_iff_right] at hf
      obtain ⟨ts,k,d,h,he⟩ := ih w hf
      let left := mismatch s .dot + best B f w
      let choices := (cuts w).map fun (a,t,b) =>
        if s.1 = complement t.1 then
          B + mismatch s .op + best B f a + mismatch t .cl + best B f b
        else 0
      change ∃ ts' k' d', Fold (s :: w) ts' k' d' ∧ k'*B+d' = largest left choices
      have skipCase (hle : largest left choices ≤ left) :
          ∃ ts' k' d', Fold (s :: w) ts' k' d' ∧ k'*B+d' = largest left choices := by
        refine ⟨_,_,_,Fold.skip s h, ?_⟩
        have hb := base_le_largest choices left
        dsimp [left] at hb hle ⊢
        omega
      rcases largest_choice left choices with e|hm
      · exact skipCase (by omega)
      · obtain ⟨⟨a,t,b⟩, hc, heq⟩ := List.mem_map.mp hm
        have hw := mem_cuts.mp hc
        have hlen := congrArg List.length hw
        simp only [List.length_append,List.length_cons] at hlen
        by_cases hp : s.1 = complement t.1
        · obtain ⟨u,k₁,d₁,h₁,e₁⟩ := ih a (by omega)
          obtain ⟨v,k₂,d₂,h₂,e₂⟩ := ih b (by omega)
          refine ⟨_,_,_,hw ▸ Fold.pair s t hp h₁ h₂, ?_⟩
          simp only [hp, if_true] at heq
          simp only [Nat.add_mul, Nat.one_mul]
          omega
        · simp only [hp, if_false] at heq
          exact skipCase (by omega)

/-- A successful score check with the indicated pair weight rules out
    every different rival trace with at least the target pair count. -/
theorem unique_of_test (B p : Nat)
    (target : Fold w (w.map Prod.snd) p 0)
    (test : best B w.length w = p*B) :
    Fold w (w.map Prod.snd) p 0 ∧
    ∀ ts k d, Fold w ts k d → ts ≠ w.map Prod.snd → k < p := by
  refine ⟨target, ?_⟩
  intro ts k d rival different
  have hd : d ≠ 0 := fun e => different (trace_of_zero rival e)
  have hb := score_le_best B rival w.length (Nat.le_refl _)
  rw [test] at hb
  by_cases h : p ≤ k
  · have := Nat.mul_le_mul_right B h
    omega
  · omega

theorem trace_length (h : Fold w ts k d) : ts.length = w.length := by
  induction h with
  | empty => rfl
  | skip _ _ ih => simp [ih]
  | pair _ _ _ _ _ ih₁ ih₂ => simp [ih₁,ih₂]

theorem delta_bound (h : Fold w ts k d) : d ≤ w.length := by
  have one (s : Site) (t : Tok) : mismatch s t ≤ 1 := by
    simp [mismatch]; split <;> omega
  induction h with
  | empty => decide
  | skip s h ih =>
    have := one s .dot
    simp only [List.length_cons]; omega
  | pair s t _ _ _ ih₁ ih₂ =>
    have := one s .op
    have := one t .cl
    simp only [List.length_cons,List.length_append]; omega

theorem zero_of_trace (h : Fold w ts k d) : ts = w.map Prod.snd → d = 0 := by
  induction h with
  | empty => simp
  | skip s h ih =>
    intro he
    obtain ⟨eq₁,eq₂⟩ := List.cons.inj he
    simp [mismatch,eq₁,ih eq₂]
  | @pair a u k d b v k' d' s t _ inside outside ih₁ ih₂ =>
    intro he
    obtain ⟨eq₁,eq₂⟩ := List.cons.inj he
    rw [List.map_append] at eq₂
    have parts := List.append_inj eq₂ (by simp [trace_length inside])
    obtain ⟨eq₃,eq₄⟩ := List.cons.inj parts.2
    simp [mismatch,eq₁,eq₃,ih₁ parts.1,ih₂ eq₄]

theorem opener_count (h : Fold w ts k d) : ts.count .op = k := by
  induction h with
  | empty => rfl
  | skip _ _ ih => simpa using ih
  | pair _ _ _ _ _ ih₁ ih₂ => simp [List.count_append,ih₁,ih₂]

theorem unique_iff_test (h : Fold w (w.map Prod.snd) p 0) :
    (∀ ts k d, Fold w ts k d → ts ≠ w.map Prod.snd → k < p) ↔
    best (w.length+1) w.length w = p*(w.length+1) := by
  constructor
  · intro unique
    obtain ⟨ts,k,d,rival,top⟩ := best_attained (w.length+1) w.length w (by omega)
    have lower := score_le_best (w.length+1) h w.length (by omega)
    by_cases same : ts = w.map Prod.snd
    · have dz := zero_of_trace rival same
      have cnt := opener_count rival
      rw [same,opener_count h] at cnt
      rw [← cnt,dz] at top
      omega
    · have lt := unique _ _ _ rival same
      have hi := delta_bound rival
      have mult := Nat.mul_le_mul_right (w.length+1) (show k+1≤p by omega)
      rw [Nat.add_mul,Nat.one_mul] at mult
      omega
  · exact fun test => (unique_of_test _ _ h test).2

end RNA.Folding

#print axioms RNA.Folding.score_le_best
#print axioms RNA.Folding.best_attained
#print axioms RNA.Folding.unique_of_test
#print axioms RNA.Folding.unique_iff_test
