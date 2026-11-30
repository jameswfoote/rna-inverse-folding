import Folding
namespace RNA.Construction
open RNA.Folding

/-- Heights are positive. Each entry is height minus one. -/
abbrev Three := Nat × Nat × Nat

def stack (n : Nat) (w : List Tok) :=
  List.replicate n Tok.op ++ w ++ List.replicate n Tok.cl

def filler : Nat → List Tok
  | 0 => []
  | n+1 => .cl :: .dot :: filler n

def arm (extra t : Nat) : List Tok :=
  List.replicate (extra+1) Tok.op ++ List.replicate t Tok.dot ++ filler extra ++ [.cl]

def front : List Tok := [.op,.op,.op,.dot,.op,.op]
def back : List Tok := [.op,.dot,.dot,.cl,.op,.dot,.cl,.cl,.dot,.cl,.cl,.cl,.cl]

def branch (extra t : Nat) := front ++ arm extra t ++ back
def clause (e : Three) (t : Nat) :=
  branch e.1 t ++ branch e.2.1 t ++ branch e.2.2 t

def target (t E : Nat) (e : Three) : List Three → List Tok
  | [] => stack 2 (clause e t)
  | f :: tail => stack 2 (clause e t) ++ stack E (target t E f tail)

def heightSum (e : Three) := e.1+e.2.1+e.2.2+3

theorem filler_stats (i : Nat) :
    (filler i).length = 2*i ∧ (filler i).count .op = 0 := by
  induction i with
  | zero => decide
  | succ i ih =>
    simp [filler,Nat.mul_succ, ih.1, ih.2]

theorem stack_stats (n : Nat) (w : List Tok) :
    (stack n w).length = w.length + 2*n ∧
    (stack n w).count .op = n + w.count .op := by
  simp [stack,List.count_replicate,List.count_append]
  omega

theorem branch_stats (i t : Nat) :
    (branch i t).length = 3*i+t+21 ∧ (branch i t).count .op = i+8 := by
  obtain ⟨hl,hc⟩ := filler_stats i
  have ft : front.length = 6 ∧ front.count .op = 5 := by decide
  have bk : back.length = 13 ∧ back.count .op = 2 := by decide
  simp [branch,arm,List.count_append,List.count_replicate,ft.1,ft.2,bk.1,bk.2,hl,hc]
  omega

theorem clause_stats (e : Three) (t : Nat) :
    (clause e t).length = 3*heightSum e+3*t+54 ∧
    (clause e t).count .op = heightSum e+21 := by
  rcases e with ⟨a,b,c⟩
  obtain ⟨h₁,g₁⟩ := branch_stats a t
  obtain ⟨h₂,g₂⟩ := branch_stats b t
  obtain ⟨h₃,g₃⟩ := branch_stats c t
  simp [heightSum,clause,h₁,h₂,h₃,g₁,g₂,g₃,List.count_append]
  omega

/-- Exact output length and number of target pairs for a nonempty edge list.
    The codomain of the actual constructor contains only three bracket tokens. -/
theorem target_stats (e : Three) (rest : List Three) (t E : Nat) :
    let m := rest.length + 1
    let H := heightSum e + (rest.map heightSum).sum
    (target t E e rest).length = 3*H + 3*m*t + 58*m + 2*E*rest.length ∧
    (target t E e rest).count .op = H + 23*m + E*rest.length := by
  induction rest generalizing e with
  | nil =>
    obtain ⟨h,g⟩ := clause_stats e t
    obtain ⟨hl,hc⟩ := stack_stats 2 (clause e t)
    simp [target,hl,hc,h,g]
    omega
  | cons f tail ih =>
    obtain ⟨h,g⟩ := clause_stats e t
    obtain ⟨hl,hc⟩ := stack_stats 2 (clause e t)
    obtain ⟨hl',hc'⟩ := stack_stats E (target t E f tail)
    obtain ⟨a,b⟩ := ih f
    simp only at a b
    simp only [target,List.length_append,List.count_append,List.length_cons,List.map_cons,
      List.sum_cons,hl,hc,hl',hc',h,g,a,b]
    simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]
    omega

/-- The actual bracket string is compatible with at least one sequence.
    Use A for each opening, U for each closing and C for every dot. -/
def letters : Tok → Site
  | .op => (.A,.op) | .cl => (.U,.cl) | .dot => (.C,.dot)

inductive Balanced : List Tok → Prop
  | empty : Balanced []
  | dot : Balanced w → Balanced (.dot :: w)
  | pair : Balanced a → Balanced b → Balanced (.op :: (a ++ .cl :: b))

theorem good_word (h : Balanced w) : Fold (w.map letters) w (w.count .op) 0 := by
  induction h with
  | empty => exact .empty
  | dot hb ih => simpa [letters] using Fold.skip (.C,.dot) ih
  | pair ha hb ih₁ ih₂ =>
    simpa [letters,List.count_append,List.count_cons] using
       Fold.pair (.A,.op) (.U,.cl) rfl ih₁ ih₂

theorem balanced_append (h : Balanced a) (h' : Balanced b) : Balanced (a++b) := by
  induction h with
  | empty => exact h'
  | dot _ ih => exact .dot ih
  | pair ha _ _ ih => simpa using Balanced.pair ha ih

theorem balanced_dots (n : Nat) : Balanced (List.replicate n .dot) := by
  induction n with
  | zero => exact .empty
  | succ n ih => exact .dot ih

theorem balanced_stack (h : Balanced w) (n : Nat) : Balanced (stack n w) := by
  induction n with
  | zero => simpa [stack] using h
  | succ n ih =>
    have last : List.replicate (n+1) Tok.cl = List.replicate n Tok.cl ++ [.cl] :=
      List.replicate_succ' .. 
    simpa only [stack, last, List.replicate_succ, List.cons_append, List.append_assoc]
        using Balanced.pair ih Balanced.empty

theorem filler_last (n : Nat) : filler (n+1) = filler n ++ [.cl,.dot] := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [filler, List.cons_append, List.cons.injEq, true_and] using congrArg (fun w : List Tok => Tok.cl :: Tok.dot :: w) ih

theorem balanced_arm (extra t : Nat) : Balanced (arm extra t) := by
  induction extra with
  | zero => simpa [arm,filler] using Balanced.pair (balanced_dots t) Balanced.empty
  | succ n ih =>
    have inner := balanced_append ih (Balanced.dot Balanced.empty)
    simpa [arm, filler_last, List.replicate_succ, List.append_assoc] using
      Balanced.pair inner Balanced.empty

theorem balanced_branch (extra t : Nat) : Balanced (branch extra t) := by
  have small := Balanced.pair (Balanced.dot (Balanced.dot Balanced.empty))
     (Balanced.pair (Balanced.dot Balanced.empty) Balanced.empty)
  have inn := balanced_append (balanced_arm extra t) small
  have w := Balanced.pair (Balanced.pair inn (Balanced.dot Balanced.empty)) Balanced.empty
  have outer := balanced_stack (Balanced.dot w) 3
  simpa [branch,front,back,stack,List.replicate_succ,List.append_assoc] using outer

theorem balanced_clause (e : Three) (t : Nat) : Balanced (clause e t) :=
  balanced_append (balanced_append (balanced_branch _ _) (balanced_branch _ _)) (balanced_branch _ _)

theorem balanced_target (t E : Nat) (e : Three) (rest : List Three) :
    Balanced (target t E e rest) := by
  induction rest generalizing e with
  | nil => exact balanced_stack (balanced_clause _ _) _
  | cons f tail ih =>
    exact balanced_append (balanced_stack (balanced_clause _ _) _) (balanced_stack (ih f) _)

theorem compatible_target (t E : Nat) (e : Three) (rest : List Three) :
    let w := target t E e rest
    Fold (w.map letters) w (w.count .op) 0 := good_word (balanced_target t E e rest)

end RNA.Construction
#print axioms RNA.Construction.target_stats
#print axioms RNA.Construction.compatible_target
