import Folding
namespace RNA.Soundness
open RNA.Folding

def Admits (w : List Site) (k : Nat) := ∃ ts d, Fold w ts k d

theorem zero (w : List Site) : Admits w 0 := free_attains w

theorem concat (h : Admits w k) (h' : Admits w' k') : Admits (w++w') (k+k') := by
  obtain ⟨ts,d,f⟩ := h
  induction f with
  | empty => simpa using h'
  | skip s tail ih =>
    obtain ⟨u,e,hu⟩ := ih
    exact ⟨_,_,Fold.skip s hu⟩
  | pair s t hp hin hout ih₁ ih₂ =>
    obtain ⟨u,e,hu⟩ := ih₂
    obtain ⟨v,e',hv⟩ := h'
    exact ⟨_,_,by simpa [List.append_assoc, Nat.add_comm, Nat.add_assoc,
      Nat.add_left_comm] using Fold.pair s t hp hin hu⟩

theorem wrap (a b : Site) (hp : a.1 = complement b.1) (h : Admits w k) :
    Admits (a :: (w ++ [b])) (k+1) := by
  obtain ⟨ts,d,f⟩ := h
  exact ⟨_,_,by simpa using Fold.pair a b hp f Fold.empty⟩

def dual : Site → Site
  | (b,.op) => (complement b,.cl)
  | (b,.cl) => (complement b,.op)
  | (b,.dot) => (complement b,.dot)

def rc (w : List Site) := (w.map dual).reverse

theorem dual_ok (s : Site) : s.1 = complement (dual s).1 := by
  rcases s with ⟨(_|_|_|_),(_|_|_)⟩ <;> rfl

theorem cross_arms (xs : List Site) (h : Admits middle k) :
    Admits (xs ++ middle ++ rc xs) (k + xs.length) := by
  induction xs with
  | nil => simpa [rc] using h
  | cons s xs ih =>
    simpa [rc, List.append_assoc, Nat.add_assoc] using wrap s (dual s) (dual_ok s) ih

/-- A fold on a subsequence can be embedded with its pair count unchanged. -/
theorem embed (h : Admits w k) : ∀ z, w.Sublist z → Admits z k := by
  obtain ⟨ts,d,f⟩ := h
  induction f with
  | empty => intro z _; exact zero z
  | skip s tail ih =>
    intro z hz
    obtain ⟨left,right,rfl,_,hsub⟩ := List.cons_sublist_iff.mp hz
    simpa using concat (zero left) (ih right hsub)
  | @pair a u k d b v k' d' s t hp inside outside ih₁ ih₂ =>
    intro z hz
    obtain ⟨left,rest,rfl,hm,hrest⟩ := List.cons_sublist_iff.mp hz
    obtain ⟨l,r,hl⟩ := List.mem_iff_append.mp hm
    obtain ⟨a',tail,rfl,ha,ht⟩ := List.append_sublist_iff.mp hrest
    obtain ⟨mid,last,rfl,hm',hb⟩ := List.cons_sublist_iff.mp ht
    obtain ⟨l',r',hm'⟩ := List.mem_iff_append.mp hm'
    have interior := concat (concat (zero r) (ih₁ a' ha)) (zero l')
    have across := wrap s t hp interior
    have whole := concat (concat (zero l) across) (concat (zero r') (ih₂ last hb))
    simpa [hl,hm',List.append_assoc,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using whole

def signal (p d : Base) (h t : Nat) : List Site :=
  List.replicate h (p,.op) ++ List.replicate t (d,.dot) ++
    List.replicate h (complement p,.cl)

theorem rc_signal (p d : Base) (h t : Nat) :
    rc (signal p d h t) = signal p (complement d) h t := by
  cases p <;> simp [signal,rc,dual,complement,List.append_assoc]

/-- Placement in two arms of equal height with complementary tips. Existing
    folds on all retained outside sites and on the intervening word survive. -/
theorem inconsistent_arms_compete (p d : Base) (h t ordinary : Nat)
    (ha : (signal p d h t).Sublist first)
    (hb : (signal p (complement d) h t).Sublist second)
    (hp : Admits front k₁) (hm : Admits middle k₂) (hs : Admits back k₃)
    (hcost : ordinary < t) :
    ∃ k, Admits (front ++ first ++ middle ++ second ++ back) k ∧
      k₁+k₂+k₃+2*h+ordinary < k := by
  have core := cross_arms (signal p d h t) hm
  rw [rc_signal] at core
  have combined := (ha.append (List.Sublist.refl middle)).append hb
  have repaired := embed core _ combined
  have result := concat (concat hp repaired) hs
  exact ⟨_,by simpa [List.append_assoc] using result, by simp [signal]; omega⟩

/-- Four observed head symbols give at most sixteen possible sign vectors. -/
def code (a b c d : Bool) : Fin 16 :=
  ⟨a.toNat + 2*b.toNat + 4*c.toNat + 8*d.toNat,
    by cases a <;> cases b <;> cases c <;> cases d <;> decide⟩

theorem code_inj (a b c d a' b' c' d' : Bool) :
    code a b c d = code a' b' c' d' → a=a' ∧ b=b' ∧ c=c' ∧ d=d' := by
  cases a <;> cases b <;> cases c <;> cases d <;>
    cases a' <;> cases b' <;> cases c' <;> cases d' <;> decide

theorem color_from_occurrences {V E : Type} (incident : E → V → Prop)
    (seen : V → Base → Bool → Prop)
    (consistent : ∀ v p, seen v p true → seen v p false → False)
    (mixed : ∀ e, ∃ x y p, incident e x ∧ incident e y ∧ seen x p true ∧ seen y p false) :
    ∃ color : V → Fin 16, ∀ e, ∃ x y, incident e x ∧ incident e y ∧ color x ≠ color y := by
  classical
  let bit (v : V) (p : Base) := decide (seen v p true)
  let assign (v : V) := code (bit v .A) (bit v .C) (bit v .G) (bit v .U)
  refine ⟨assign, ?_⟩
  intro e
  obtain ⟨x,y,p,hx,hy,on,off⟩ := mixed e
  refine ⟨x,y,hx,hy,?_⟩
  intro he
  have bits := code_inj _ _ _ _ _ _ _ _ he
  have bx : bit x p = true := by simp [bit,on]
  have by' : bit y p = false := by simpa [bit] using (fun h => consistent y p h off)
  cases p <;> simp_all

end RNA.Soundness
#print axioms RNA.Soundness.inconsistent_arms_compete
#print axioms RNA.Soundness.color_from_occurrences
