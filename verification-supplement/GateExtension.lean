import GateDesign93
import Construction

namespace RNA.GateExtension
open RNA.Folding RNA.GeometryBridge

/-- Strict optimality quantified over all parses of a finite word. -/
def Strict (w : List Site) (tags : List Tok) (p : Nat) : Prop :=
  ∀ {ts k d}, Fold w ts k d → ts ≠ tags → k < p

def splice {α : Type} (i : Nat) (insert original : List α) :=
  original.take i ++ insert ++ original.drop i

theorem append_folds (f : Fold w a k d) (g : Fold v b m e) :
    ∃ e', Fold (w++v) (a++b) (k+m) e' := by
  induction f with
  | empty => exact ⟨_,by simpa using g⟩
  | skip s tail ih =>
    obtain ⟨_,new⟩ := ih
    exact ⟨_,Fold.skip s new⟩
  | @pair a u k d b t k' d' x y hp inside outside _ ih =>
    obtain ⟨_,new⟩ := ih
    have joined := Fold.pair x y hp inside new
    exact ⟨_,by simpa [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using joined⟩

private theorem splice_cons {α : Type} (i : Nat) (g w : List α) (x : α) :
    splice (i+1) g (x::w) = x :: splice i g w := by simp [splice]

private theorem splice_inside {α : Type} (i : Nat) (g a b : List α) (bound : i≤a.length) :
    splice i g (a++b) = splice i g a ++ b := by
  simp [splice,List.take_append_of_le_length bound,List.drop_append,Nat.sub_eq_zero_of_le bound,
    List.append_assoc]

private theorem splice_after {α : Type} (i : Nat) (g a b : List α) (bound : a.length≤i) :
    splice i g (a++b) = a ++ splice (i-a.length) g b := by
  simp [splice,List.take_append,List.take_of_length_le bound,List.drop_append,List.drop_of_length_le bound,
    List.append_assoc]

/-- A compatible balanced subword can be inserted into any backbone gap of any rival.
    The actual bracket trace is transported and the number of pairs increases additively. -/
theorem insert_fold (f : Fold w ts k d) (g : Fold gap u m e) (i : Nat) :
    ∃ e', Fold (splice i gap w) (splice i u ts) (k+m) e' := by
  induction f generalizing i with
  | empty =>
    exact ⟨_,by simpa [splice] using g⟩
  | skip s tail ih =>
    cases i with
    | zero =>
      obtain ⟨_,new⟩ := append_folds g (Fold.skip s tail)
      exact ⟨_,by simpa [splice,Nat.add_comm] using new⟩
    | succ i =>
      obtain ⟨_,new⟩ := ih i
      rw [splice_cons,splice_cons]
      exact ⟨_,Fold.skip s new⟩
  | @pair a u' k d b v k' d' x y hp inner outer ih₁ ih₂ =>
    cases i with
    | zero =>
      obtain ⟨_,new⟩ := append_folds g (Fold.pair x y hp inner outer)
      exact ⟨_,by simpa [splice,Nat.add_comm] using new⟩
    | succ i =>
      rw [splice_cons,splice_cons]
      have len := trace_length inner
      by_cases first : i≤a.length
      · obtain ⟨_,new⟩ := ih₁ i
        rw [splice_inside i gap a _ first,splice_inside i u u' _ (by omega)]
        exact ⟨_,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Fold.pair x y hp new outer⟩
      · have bound : a.length≤i := by omega
        have step : i-a.length=(i-a.length-1)+1 := by omega
        obtain ⟨_,new⟩ := ih₂ (i-a.length-1)
        rw [splice_after i gap a _ bound,splice_after i u u' _ (by omega),len,step,splice_cons,splice_cons]
        exact ⟨_,by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Fold.pair x y hp inner new⟩

private theorem splice_injective {α : Type} (i : Nat) (g x y : List α) (lengths : x.length=y.length) :
    splice i g x = splice i g y → x=y := by
  induction i generalizing x y with
  | zero => simp [splice]
  | succ i ih =>
    cases x <;> cases y
    · simp
    · simp at lengths
    · simp at lengths
    · rw [splice_cons,splice_cons]
      intro same
      obtain ⟨head,tail⟩ := List.cons.inj same
      rw [head,ih _ _ (by simpa using lengths) tail]

/-- Removing a designed collection of internal pairs and dots in a single contour
    gap preserves strict optimality on the retained positions. Only compatibility of
    the removed target subword is needed. -/
theorem project_gap (i : Nat) (sub : Fold gap u m e) (hlen : w.length=tags.length)
    (large : Strict (splice i gap w) (splice i u tags) (k+m)) : Strict w tags k := by
  intro rival n d f diff
  obtain ⟨_,lifted⟩ := insert_fold f sub i
  have separate : splice i u rival ≠ splice i u tags :=
    fun h => diff (splice_injective i u rival tags ((trace_length f).trans hlen) h)
  have bound := large lifted separate
  omega

theorem strict_of_physical (word : Nat → Site) (s n p : Nat) (tags : List Tok)
    (design : PhysicalDesign word s n p tags) : Strict (slice word s n) tags p := by
  obtain ⟨T,tc,ct,tt,_,unique⟩ := design
  have len (s m : Nat) : (slice word s m).length = m := by
    induction m generalizing s with
    | zero => rfl
    | succ m ih => simp [slice,ih]
  intro rival k d f diff
  by_cases lower : k<p
  · exact lower
  have span : slice word s (slice word s n).length = slice word s n := by rw [len]
  obtain ⟨M,mc,cm,mt⟩ := parse_realizes_matching f word s span
  rw [len] at mc mt
  have score : p≤(slice (symbol M) s n).count .op := by rw [mt,parse_pairs_eq_openers f]; omega
  have same := unique M mc cm score
  have symbolEq : symbol M=symbol T := by
    funext i
    classical
    simp only [symbol,same]
  exact (diff (by rw [←mt,symbolEq,tt])).elim

end RNA.GateExtension

namespace RNA.GateExtension
open RNA.Folding RNA.GeometryBridge
open RNA.GateCNF (lo)

def op (x : Base) : Site := (x,.op)
def cl (x : Base) : Site := (complement x,.cl)
def dot (x : Base) : Site := (x,.dot)

def twoLevels (p q d e : Base) : List Site := [op p,op q,dot d,cl q,dot e,cl p]
def twoDots (p d e : Base) : List Site := [op p,dot d,dot e,cl p]
def oneDot (p d : Base) : List Site := [op p,dot d,cl p]

private theorem strict_upper (w : List Site) (p : Nat) (short : w.length < 7)
    (count : (w.map Prod.snd).count .op=p) (strict : Strict w (w.map Prod.snd) p) :
    best 7 w.length w ≤ 7*p := by
  obtain ⟨ts,k,d,f,score⟩ := best_attained 7 w.length w (Nat.le_refl _)
  by_cases same : ts=w.map Prod.snd
  · have dz := zero_of_trace f same
    have pairs := parse_pairs_eq_openers f
    rw [same,count] at pairs
    omega
  · have less := strict f same
    have bounded := delta_bound f
    omega

private theorem two_level_test (p q d e : Base) :
    (p=q ∧ d=e ∧ lo p ≠ lo e) ∨ 14 < best 7 6 (twoLevels p q d e) := by
  cases p <;> cases q <;> cases d <;> cases e <;> decide

private theorem two_dot_test (p d e : Base) :
    (d=e ∧ lo p ≠ lo e) ∨ 7 < best 7 4 (twoDots p d e) := by
  cases p <;> cases d <;> cases e <;> decide

private theorem one_dot_test (p d : Base) :
    lo p ≠ lo d ∨ 7 < best 7 3 (oneDot p d) := by
  cases p <;> cases d <;> decide

theorem marked_neighbors (p q d e : Base)
    (strict : Strict (twoLevels p q d e) ((twoLevels p q d e).map Prod.snd) 2) :
    p=q ∧ d=e ∧ lo p ≠ lo e := by
  have up : best 7 6 (twoLevels p q d e) ≤ 14 := strict_upper _ _ (by change 6<7; decide) (by rfl) strict
  rcases two_level_test p q d e with ok|bad
  · exact ok
  · omega

theorem marked_dots (p d e : Base)
    (strict : Strict (twoDots p d e) ((twoDots p d e).map Prod.snd) 1) :
    d=e ∧ lo p ≠ lo e := by
  have up : best 7 4 (twoDots p d e) ≤ 7 := strict_upper _ _ (by change 4<7; decide) (by rfl) strict
  rcases two_dot_test p d e with ok|bad
  · exact ok
  · omega

theorem marked_tip (p d : Base) (strict : Strict (oneDot p d) ((oneDot p d).map Prod.snd) 1) :
    lo p ≠ lo d := by
  have up : best 7 3 (oneDot p d) ≤ 7 := strict_upper _ _ (by change 3<7; decide) (by rfl) strict
  rcases one_dot_test p d with ok|bad
  · exact ok
  · omega

end RNA.GateExtension

namespace RNA.GateExtension
open RNA.Folding RNA.GeometryBridge
open RNA.GateCNF (lo)

abbrev SelfStrict (w : List Site) (p : Nat) := Strict w (w.map Prod.snd) p

private theorem self_project (w : List Site) (i : Nat) (f : Fold gap (gap.map Prod.snd) m d)
    (big : SelfStrict (splice i gap w) (p+m)) : SelfStrict w p := by
  apply project_gap i f (by simp)
  have eq : (splice i gap w).map Prod.snd = splice i (gap.map Prod.snd) (w.map Prod.snd) := by
    simp [splice,List.map_take,List.map_drop]
  rw [←eq]
  exact @big

private theorem double_comp (p : Base) : complement (complement p) = p := by cases p <;> rfl

private theorem dot_fold (ds : List Base) :
    ∃ d, Fold (ds.map dot) ((ds.map dot).map Prod.snd) 0 d := by
  induction ds with
  | nil => exact ⟨0,.empty⟩
  | cons x xs ih =>
    obtain ⟨_,f⟩ := ih
    exact ⟨_,Fold.skip (dot x) f⟩

/-- A marked signal arm with explicit bases. The terminal has an arbitrary positive
    number of dots; the final dot on each face is stored separately. -/
inductive Arm where
  | tip (head mark : Base) (otherDots : List Base)
  | layer (head mark : Base) (inner : Arm)

def Arm.head : Arm → Base | .tip p _ _ | .layer p _ _ => p
def Arm.mark : Arm → Base | .tip _ d _ | .layer _ d _ => d

def Arm.word : Arm → List Site
  | .tip p d ds => op p :: (ds.map dot ++ [dot d,cl p])
  | .layer p d inner => op p :: (inner.word ++ [dot d,cl p])

def Arm.core : Arm → List Site
  | .tip _ _ ds => ds.map dot
  | .layer _ _ inner => inner.word

def Arm.coreScore : Arm → Nat
  | .tip _ _ _ => 0
  | .layer _ _ inner => inner.coreScore+1

def Arm.score (a : Arm) : Nat := a.coreScore+1

def Arm.opens : Arm → List Base
  | .tip p _ _ => [p]
  | .layer p _ inner => p :: inner.opens

def Arm.dots : Arm → List Base
  | .tip _ d ds => d :: ds
  | .layer _ d inner => d :: inner.dots

theorem Arm.decompose (a : Arm) : a.word = op a.head :: (a.core ++ [dot a.mark, cl a.head]) := by
  cases a <;> rfl

private theorem wrap_mark (p e : Base) (f : Fold w ts k d) :
    ∃ d', Fold (op p :: (w ++ [dot e,cl p])) (.op :: (ts ++ [.dot,.cl])) (k+1) d' := by
  obtain ⟨v,ext⟩ := append_folds f (Fold.skip (dot e) Fold.empty)
  have wrap := Fold.pair (op p) (cl p) (double_comp p).symm ext Fold.empty
  refine ⟨mismatch (op p) .op+v+mismatch (cl p) .cl+0,?_⟩
  simpa [List.append_assoc] using wrap

theorem Arm.target_folds (a : Arm) :
    (∃ d, Fold a.core (a.core.map Prod.snd) a.coreScore d) ∧
    (∃ d, Fold a.word (a.word.map Prod.snd) a.score d) := by
  have extend (b : Arm) (f : ∃ d, Fold b.core (b.core.map Prod.snd) b.coreScore d) :
      (∃ d, Fold b.core (b.core.map Prod.snd) b.coreScore d) ∧
      (∃ d, Fold b.word (b.word.map Prod.snd) b.score d) := by
    refine ⟨f,?_⟩
    obtain ⟨_,mark⟩ := f
    obtain ⟨d,wrapped⟩ := wrap_mark b.head b.mark mark
    refine ⟨d,?_⟩
    rw [b.decompose]
    simpa [Arm.score,op,dot,cl] using wrapped
  induction a with
  | tip p e ds => exact extend _ (dot_fold ds)
  | layer p e inner ih => exact extend _ ih.2

private theorem interior_strict (p e : Base) (inner : Arm)
    (strict : SelfStrict (Arm.layer p e inner).word (Arm.layer p e inner).score) :
    SelfStrict inner.word inner.score := by
  intro ts k d f diff
  obtain ⟨_,lifted⟩ := wrap_mark p e f
  have different : .op :: (ts ++ [.dot,.cl]) ≠ ((Arm.layer p e inner).word.map Prod.snd) := by
    intro same
    apply diff
    simpa [Arm.word,op,dot,cl] using same
  have bound := strict lifted different
  change k+1 < inner.score+1 at bound
  omega

private theorem tip_uniform (p e : Base) (ds : List Base)
    (strict : SelfStrict (Arm.tip p e ds).word 1) :
    (∀ x∈ds, x=e) ∧ lo p ≠ lo e := by
  induction ds with
  | nil =>
    exact ⟨by simp,marked_tip p e strict⟩
  | cons d ds ih =>
    obtain ⟨_,others⟩ := dot_fold ds
    have small : SelfStrict (twoDots p d e) 1 :=
      self_project _ 2 others (by
        change SelfStrict (op p :: dot d :: (ds.map dot ++ [dot e,cl p])) (1+0)
        exact @strict)
    obtain ⟨same,otherClass⟩ := marked_dots p d e small
    obtain ⟨_,one⟩ := dot_fold [d]
    have shrunk : SelfStrict (Arm.tip p e ds).word 1 :=
      self_project _ 1 one (by
        change SelfStrict (op p :: dot d :: (ds.map dot ++ [dot e,cl p])) (1+0)
        exact @strict)
    obtain ⟨all,_⟩ := ih shrunk
    exact ⟨by simpa [same] using all,otherClass⟩

/-- For every height and positive terminal multiplicity, unique optimality of the
    actual arbitrarily labelled arm forces all openings to agree and all dots to agree
    in the opposite complement class. Equalities are derived at each successive face. -/
theorem arm_uniform (a : Arm) (strict : SelfStrict a.word a.score) :
    (∀ x∈a.opens, x=a.head) ∧ (∀ x∈a.dots, x=a.mark) ∧ lo a.head ≠ lo a.mark := by
  induction a with
  | tip p e ds =>
    obtain ⟨all,diff⟩ := tip_uniform p e ds strict
    refine ⟨by simp [Arm.opens,Arm.head],?_,diff⟩
    simpa [Arm.dots,Arm.mark] using all
  | layer p e inner ih =>
    obtain ⟨allOpen,allDot,_⟩ := ih (interior_strict p e inner strict)
    obtain ⟨_,coreFold⟩ := inner.target_folds.1
    have small : SelfStrict (twoLevels p inner.head inner.mark e) 2 := by
      apply self_project _ 2 coreFold
      have words : splice 2 inner.core (twoLevels p inner.head inner.mark e) =
                     (Arm.layer p e inner).word := by
        rw [Arm.word,inner.decompose]
        simp [splice,twoLevels,List.append_assoc]
      rw [words]
      have score : 2+inner.coreScore=(Arm.layer p e inner).score := by
        simp only [Arm.score,Arm.coreScore]; omega
      rw [score]
      exact @strict
    obtain ⟨heads,marks,other⟩ := marked_neighbors p inner.head inner.mark e small
    refine ⟨?_,?_,other⟩
    · intro x hx
      rcases List.mem_cons.mp hx with first | rest
      · exact first
      · exact (allOpen x rest).trans heads.symm
    · intro x hx
      rcases List.mem_cons.mp hx with first | rest
      · exact first
      · exact (allDot x rest).trans marks

end RNA.GateExtension

#print axioms RNA.GateExtension.project_gap
#print axioms RNA.GateExtension.marked_neighbors
#print axioms RNA.GateExtension.arm_uniform

namespace RNA.GateExtension
open RNA.Folding RNA.GeometryBridge RNA.GateCNF

def atSite (w : List Site) (i : Nat) : Site := w[i]?.getD (.A,.dot)

private theorem slice_atSite (w : List Site) : slice (atSite w) 0 w.length = w := by
  have shift (f : Nat → Site) (s n : Nat) :
      slice f (s+1) n = slice (fun i => f (i+1)) s n := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => simp [slice,ih]
  induction w with
  | nil => rfl
  | cons x xs ih =>
    change x :: slice (atSite (x::xs)) 1 xs.length = x::xs
    rw [shift]
    exact congrArg (List.cons x) ih

private theorem reframe {w v : List Site} {p q : Nat} (h : SelfStrict w p) (eq : w=v) (size : p=q) :
    SelfStrict v q := by
  subst v; subst q; exact @h

theorem remove_between (l r : List Site) (f : Fold g (g.map Prod.snd) m d)
    (h : SelfStrict (l++g++r) (p+m)) : SelfStrict (l++r) p := by
  apply self_project _ l.length f
  exact reframe (@h) (by simp [splice]) rfl

/-- The three suppressed innermost subwords can have arbitrary lengths. The four
    retained blocks are the parts of the 93-word before, between and after the slots. -/
theorem remove_three (a b c d : List Site)
    (f₁ : Fold g₁ (g₁.map Prod.snd) m₁ d₁) (f₂ : Fold g₂ (g₂.map Prod.snd) m₂ d₂)
    (f₃ : Fold g₃ (g₃.map Prod.snd) m₃ d₃)
    (h : SelfStrict (a++g₁++b++g₂++c++g₃++d) (p+m₁+m₂+m₃)) :
    SelfStrict (a++b++c++d) p := by
  have h₁ : SelfStrict (a++(b++g₂++c++g₃++d)) ((p+m₃)+m₂) := by
    apply remove_between a _ f₁
    exact reframe (@h) (by simp [List.append_assoc]) (by omega)
  have h₂ : SelfStrict ((a++b)++(c++g₃++d)) (p+m₃) := by
    apply remove_between (a++b) _ f₂
    exact reframe (@h₁) (by simp [List.append_assoc]) rfl
  apply remove_between (a++b++c) d f₃
  exact reframe (@h₂) (by simp [List.append_assoc]) rfl

theorem fixed_gate_from_strict (w : List Site) (tags : w.map Prod.snd = RNA.Witness93.word.map Prod.snd)
    (targetFold : ∃ k d, Fold w (w.map Prod.snd) k d) (strict : SelfStrict w 33) :
    Good (fun i => (atSite w i.val).1) := by
  obtain ⟨k,d,f⟩ := targetFold
  have count := parse_pairs_eq_openers f
  have goalCount := parse_pairs_eq_openers RNA.Witness93.target
  rw [tags,goalCount] at count
  have dz := zero_of_trace f rfl
  subst k; subst d
  have design := certified_physical_design (atSite w) 0 w 33 (slice_atSite w)
    ⟨f,fun _ _ _ rival diff => strict rival diff⟩
  have lengths := congrArg List.length tags
  simp only [List.length_map] at lengths
  have n : w.length = 93 := lengths.trans (RNA.Certificate.span_length _ _ _)
  rw [tags,n] at design
  exact GatePhysicalBridge.gate_of_unsat GateDecision.exact_unsat _ design

/-- Four retained levels of a signal with an arbitrary fourth-level interior. -/
structure Window where
  p₁ : Base
  e₁ : Base
  p₂ : Base
  e₂ : Base
  p₃ : Base
  e₃ : Base
  fourth : Arm

def Window.arm (w : Window) : Arm := .layer w.p₁ w.e₁ (.layer w.p₂ w.e₂ (.layer w.p₃ w.e₃ w.fourth))
def Window.before (w : Window) : List Site := [op w.p₁,op w.p₂,op w.p₃,op w.fourth.head]
def Window.after (w : Window) : List Site :=
  [dot w.fourth.mark,cl w.fourth.head,dot w.e₃,cl w.p₃,dot w.e₂,cl w.p₂,dot w.e₁,cl w.p₁]

theorem Window.split (w : Window) : w.arm.word = w.before ++ w.fourth.core ++ w.after := by
  simp only [Window.arm,Arm.word]
  rw [w.fourth.decompose]
  simp [Window.before,Window.after,List.append_assoc]

theorem Window.score (w : Window) : w.arm.score=4+w.fourth.coreScore := by
  simp [Window.arm,Arm.score,Arm.coreScore]; omega

end RNA.GateExtension

namespace RNA.GateExtension
open RNA.Folding RNA.GeometryBridge RNA.GateCNF

def weight (w : List Site) := (w.map Prod.snd).count .op
def Admitted (w : List Site) := ∃ k d, Fold w (w.map Prod.snd) k d
abbrev UniqueWord (w : List Site) := SelfStrict w (weight w)
def enclose (p : Base) (w : List Site) := op p :: (w++[cl p])

private theorem admitted_dots (ds : List Base) : Admitted (ds.map dot) := by
  obtain ⟨d,f⟩ := dot_fold ds
  exact ⟨_,d,f⟩

private theorem admitted_join (ha : Admitted a) (hb : Admitted b) : Admitted (a++b) := by
  obtain ⟨_,_,f⟩ := ha
  obtain ⟨_,_,g⟩ := hb
  obtain ⟨d,h⟩ := append_folds f g
  exact ⟨_,d,by simpa using h⟩

private theorem admitted_enclose (p : Base) (ha : Admitted a) : Admitted (enclose p a) := by
  obtain ⟨_,_,f⟩ := ha
  have wrapped := Fold.pair (op p) (cl p) (double_comp p).symm f Fold.empty
  exact ⟨_,_,by simpa [enclose,op,cl] using wrapped⟩

private theorem unique_left (h : UniqueWord (a++b)) (hb : Admitted b) : UniqueWord a := by
  obtain ⟨m,_,g⟩ := hb
  have count : weight b=m := parse_pairs_eq_openers g
  intro ts k d f diff
  obtain ⟨_,joined⟩ := append_folds f g
  have neq : ts++b.map Prod.snd ≠ (a++b).map Prod.snd := by simpa using diff
  have bound := h joined neq
  simp [weight,List.count_append] at bound ⊢
  unfold weight at count
  omega

private theorem unique_right (h : UniqueWord (a++b)) (ha : Admitted a) : UniqueWord b := by
  obtain ⟨m,_,f⟩ := ha
  have count : weight a=m := parse_pairs_eq_openers f
  intro ts k d g diff
  obtain ⟨_,joined⟩ := append_folds f g
  have neq : a.map Prod.snd ++ ts ≠ (a++b).map Prod.snd := by simpa using diff
  have bound := h joined neq
  simp [weight,List.count_append] at bound ⊢
  unfold weight at count
  omega

private theorem unique_enclosed (h : UniqueWord (enclose p a)) : UniqueWord a := by
  intro ts k d f diff
  have wrapped := Fold.pair (op p) (cl p) (double_comp p).symm f Fold.empty
  have neq : .op::(ts++[.cl]) ≠ (enclose p a).map Prod.snd := by
    simpa [enclose,op,cl] using diff
  have bound := h wrapped neq
  simp [weight,enclose,op,cl,List.count_append] at bound ⊢
  omega

/-- Seven arbitrary core-pair opening bases and five arbitrary core dot bases. Each
    closing base is its opening's complement, as required by target compatibility. -/
structure Frame where
  a : Base
  b : Base
  c : Base
  d : Base
  e : Base
  x : Base
  y : Base
  mark₀ : Base
  mark₁ : Base
  mark₂ : Base
  mark₃ : Base
  mark₄ : Base

def Frame.side (f : Frame) : List Site :=
  enclose f.x [dot f.mark₁,dot f.mark₂] ++ enclose f.y [dot f.mark₃]

def Frame.fill (f : Frame) (w : List Site) : List Site :=
  enclose f.a (enclose f.b (enclose f.c ([dot f.mark₀] ++
    enclose f.d (enclose f.e (w++f.side) ++ [dot f.mark₄]))))

def Frame.pre (f : Frame) := [op f.a,op f.b,op f.c,dot f.mark₀,op f.d,op f.e]
def Frame.post (f : Frame) :=
  [op f.x,dot f.mark₁,dot f.mark₂,cl f.x,op f.y,dot f.mark₃,cl f.y,cl f.e,
   dot f.mark₄,cl f.d,cl f.c,cl f.b,cl f.a]

theorem Frame.split (f : Frame) (w : List Site) : f.fill w = f.pre ++ w ++ f.post := by
  simp [Frame.fill,Frame.pre,Frame.post,Frame.side,enclose,List.append_assoc]

private theorem Frame.side_ok (f : Frame) : Admitted f.side :=
  admitted_join (admitted_enclose _ (admitted_dots [f.mark₁,f.mark₂]))
    (admitted_enclose _ (admitted_dots [f.mark₃]))

theorem Frame.admitted (f : Frame) (w : List Site) (h : Admitted w) : Admitted (f.fill w) :=
  admitted_enclose _ <| admitted_enclose _ <| admitted_enclose _ <|
  admitted_join (admitted_dots [f.mark₀]) <| admitted_enclose _ <|
  admitted_join (admitted_enclose _ (admitted_join h f.side_ok)) (admitted_dots [f.mark₄])

theorem Frame.arm_unique (f : Frame) (w : List Site) (h : UniqueWord (f.fill w)) : UniqueWord w := by
  have a := @unique_enclosed f.a _ (@h)
  have b := @unique_enclosed f.b _ (@a)
  have c := @unique_enclosed f.c _ (@b)
  have d := @unique_right _ _ (@c) (admitted_dots [f.mark₀])
  have e := @unique_enclosed f.d _ (@d)
  have x := @unique_left _ _ (@e) (admitted_dots [f.mark₄])
  have y := @unique_enclosed f.e _ (@x)
  exact @unique_left _ _ (@y) f.side_ok

theorem Frame.weight (f : Frame) (w : List Site) : weight (f.fill w) = 7 + weight w := by
  rw [f.split]
  simp [RNA.GateExtension.weight,Frame.pre,Frame.post,op,cl,dot,List.count_append]; omega

def Window.short (w : Window) : Arm :=
  .layer w.p₁ w.e₁ (.layer w.p₂ w.e₂ (.layer w.p₃ w.e₃ (.tip w.fourth.head w.fourth.mark [])))

theorem Window.short_split (w : Window) : w.short.word = w.before ++ w.after := rfl

private theorem arm_admitted (a : Arm) : Admitted a.word := by
  obtain ⟨d,f⟩ := a.target_folds.2
  exact ⟨_,d,f⟩

private theorem arm_weight (a : Arm) : weight a.word = a.score := by
  obtain ⟨_,f⟩ := a.target_folds.2
  exact parse_pairs_eq_openers f

structure Branch where
  frame : Frame
  window : Window

def Branch.long (b : Branch) := b.frame.fill b.window.arm.word
def Branch.short (b : Branch) := b.frame.fill b.window.short.word
def Branch.left (b : Branch) := b.frame.pre ++ b.window.before
def Branch.right (b : Branch) := b.window.after ++ b.frame.post

theorem Branch.long_split (b : Branch) : b.long = b.left ++ b.window.fourth.core ++ b.right := by
  rw [Branch.long,b.frame.split,b.window.split]
  simp [Branch.left,Branch.right,List.append_assoc]

theorem Branch.short_split (b : Branch) : b.short = b.left ++ b.right := by
  rw [Branch.short,b.frame.split,b.window.short_split]
  simp [Branch.left,Branch.right,List.append_assoc]

def longClause (a b c : Branch) := a.long ++ b.long ++ c.long
def shortClause (a b c : Branch) := a.short ++ b.short ++ c.short

theorem short_tags (a b c : Branch) :
    (shortClause a b c).map Prod.snd = RNA.Witness93.word.map Prod.snd := by rfl

theorem long_score (a b c : Branch) :
    weight (longClause a b c) = 33 + a.window.fourth.coreScore +
      b.window.fourth.coreScore + c.window.fourth.coreScore := by
  have add (u v : List Site) : weight (u++v)=weight u+weight v := by simp [weight,List.count_append]
  simp only [longClause,add,Branch.long,Frame.weight,arm_weight,Window.score]
  omega

/-- For arbitrary arm heights at least four and arbitrary positive terminal lengths,
    a unique full clause projects to the verified finite gate. The surrounding frames
    carry all arbitrary letters allowed by target compatibility. -/
theorem gate_for_arbitrary_arms (a b c : Branch) (h : UniqueWord (longClause a b c)) :
    Good (fun i => (atSite (shortClause a b c) i.val).1) := by
  obtain ⟨_,f₁⟩ := a.window.fourth.target_folds.1
  obtain ⟨_,f₂⟩ := b.window.fourth.target_folds.1
  obtain ⟨_,f₃⟩ := c.window.fourth.target_folds.1
  let A := a.left
  let B := a.right ++ b.left
  let C := b.right ++ c.left
  let D := c.right
  have large : SelfStrict (A++a.window.fourth.core++B++b.window.fourth.core++C++c.window.fourth.core++D)
      (33+a.window.fourth.coreScore+b.window.fourth.coreScore+c.window.fourth.coreScore) := by
    have eq : longClause a b c = A++a.window.fourth.core++B++b.window.fourth.core++C++c.window.fourth.core++D := by
      simp [longClause,Branch.long_split,A,B,C,D,List.append_assoc]
    rw [←eq,←long_score]
    exact @h
  have small : SelfStrict (shortClause a b c) 33 := by
    have eq : shortClause a b c = A++B++C++D := by
      simp [shortClause,Branch.short_split,A,B,C,D,List.append_assoc]
    rw [eq]
    intro ts k d' f diff
    exact remove_three A B C D f₁ f₂ f₃ (@large) f diff
  have folded : Admitted (shortClause a b c) :=
    admitted_join (admitted_join (a.frame.admitted _ (arm_admitted _))
      (b.frame.admitted _ (arm_admitted _))) (c.frame.admitted _ (arm_admitted _))
  exact fixed_gate_from_strict _ (short_tags a b c) folded (@small)

end RNA.GateExtension
#print axioms RNA.GateExtension.gate_for_arbitrary_arms

namespace RNA.GateExtension
open RNA.Folding RNA.GeometryBridge RNA.GateCNF

def Arm.terminal : Arm → Nat
  | .tip _ _ ds => ds.length+1
  | .layer _ _ inner => inner.terminal

private theorem filler_extend (n : Nat) :
    RNA.Construction.filler n ++ [.cl,.dot] = RNA.Construction.filler (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change .cl :: .dot :: (RNA.Construction.filler n ++ [.cl,.dot]) =
       .cl :: .dot :: RNA.Construction.filler (n+1)
    rw [ih]

theorem arm_is_printed (a : Arm) :
    a.word.map Prod.snd = RNA.Construction.arm a.coreScore a.terminal := by
  induction a with
  | tip p e ds =>
    have dsTags : (ds.map dot).map Prod.snd = List.replicate ds.length Tok.dot := by
      induction ds with
      | nil => rfl
      | cons x xs ih => exact congrArg (List.cons .dot) ih
    simp only [Arm.word,Arm.coreScore,Arm.terminal,List.map_cons,List.map_append,dsTags]
    simp [RNA.Construction.arm,RNA.Construction.filler,op,dot,cl,
      List.replicate_succ' (n:=ds.length) (a:=Tok.dot),List.append_assoc]
  | layer p e inner ih =>
    simp only [Arm.word,Arm.coreScore,Arm.terminal,List.map_cons,List.map_append,ih]
    unfold RNA.Construction.arm
    rw [List.replicate_succ (n:=inner.coreScore+1) (a:=Tok.op),←filler_extend inner.coreScore]
    simp [op,dot,cl,List.append_assoc]

theorem branch_is_printed (b : Branch) :
    b.long.map Prod.snd = RNA.Construction.branch b.window.arm.coreScore b.window.arm.terminal := by
  rw [Branch.long,Frame.split,List.map_append,List.map_append,arm_is_printed]
  rfl

theorem clause_is_printed (a b c : Branch) (t : Nat)
    (ta : a.window.arm.terminal=t) (tb : b.window.arm.terminal=t) (tc : c.window.arm.terminal=t) :
    (longClause a b c).map Prod.snd = RNA.Construction.clause
      (a.window.arm.coreScore,b.window.arm.coreScore,c.window.arm.coreScore) t := by
  simp [longClause,branch_is_printed,RNA.Construction.clause,ta,tb,tc]

def Arm.closes (a : Arm) : List Base := (a.opens.map complement).reverse

/-- All openers equal p; all closers equal its complement; all dots equal the arm's
    common marker, which lies in the other complementary class. -/
def Conforms (p : Base) (a : Arm) : Prop :=
  (∀ x ∈ a.opens, x=p) ∧ (∀ x ∈ a.closes, x=complement p) ∧
  (∀ x ∈ a.dots, x=a.mark) ∧ lo p ≠ lo a.mark

private theorem conforms (b : Branch) (h : UniqueWord b.long) :
    Conforms b.window.p₁ b.window.arm := by
  have inner : SelfStrict b.window.arm.word b.window.arm.score := by
    rw [←arm_weight]
    exact @Frame.arm_unique b.frame _ (@h)
  obtain ⟨opens,dots,cls⟩ := arm_uniform b.window.arm (@inner)
  refine ⟨opens,?_,dots,cls⟩
  intro x hx
  obtain ⟨v,mem,rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
  exact congrArg complement (opens v mem)

set_option maxHeartbeats 3000000 in
theorem long_rules (a b c : Branch) (h : UniqueWord (longClause a b c)) :
    Conforms a.window.p₁ a.window.arm ∧ Conforms a.window.p₁ b.window.arm ∧
    Conforms a.window.p₁ c.window.arm ∧
    (a.window.arm.mark ≠ b.window.arm.mark ∨ a.window.arm.mark ≠ c.window.arm.mark) := by
  have va (x : Branch) : Admitted x.long := x.frame.admitted _ (arm_admitted _)
  have ab : UniqueWord (a.long++b.long) := @unique_left _ _ (@h) (va c)
  have ah : UniqueWord a.long := @unique_left _ _ (@ab) (va b)
  have bh : UniqueWord b.long := @unique_right _ _ (@ab) (va a)
  have ch : UniqueWord c.long := @unique_right _ _ (@h) (admitted_join (va a) (va b))
  let word := fun i : Pos => (atSite (shortClause a b c) i.val).1
  have good : Good word := gate_for_arbitrary_arms a b c (@h)
  obtain ⟨heads,dots,_,both⟩ := (good_iff word).mp good
  have hb : a.window.p₁=b.window.p₁ := heads 37 (by decide)
  have hc : a.window.p₁=c.window.p₁ := heads 68 (by decide)
  refine ⟨conforms a (@ah),(by rw [hb]; exact conforms b (@bh)),(by rw [hc]; exact conforms c (@ch)),?_⟩
  have d₁ : word 10=a.window.arm.mark := dots (10,16) (by decide)
  have d₂ : word 41=b.window.arm.mark := dots (41,47) (by decide)
  have d₃ : word 72=c.window.arm.mark := dots (72,78) (by decide)
  rw [d₁,d₂,d₃] at both
  exact both

/-- Physical unique optimality implies the full clause necessity statement for arbitrary
    arm lengths and terminal runs, with completely free target-compatible base labels. -/
theorem physical_arbitrary_gate (a b c : Branch)
    (design : PhysicalDesign (atSite (longClause a b c)) 0 (longClause a b c).length
                 (weight (longClause a b c)) ((longClause a b c).map Prod.snd)) :
    Conforms a.window.p₁ a.window.arm ∧ Conforms a.window.p₁ b.window.arm ∧
    Conforms a.window.p₁ c.window.arm ∧
    (a.window.arm.mark ≠ b.window.arm.mark ∨ a.window.arm.mark ≠ c.window.arm.mark) := by
  apply long_rules
  have strict := @strict_of_physical _ _ _ _ _ design
  rw [slice_atSite] at strict
  exact @strict

end RNA.GateExtension
#print axioms RNA.GateExtension.clause_is_printed
#print axioms RNA.GateExtension.physical_arbitrary_gate
