import Folding
import Std.Sat.CNF
import Std.Sat.CNF.Dimacs

namespace RNA.GateCNF
open RNA.Folding Std.Sat

abbrev Pos := Fin 93
abbrev Edge := Pos × Pos
inductive Rel where | pair | same | sameClass deriving Repr, DecidableEq, BEq
structure Key where
  kind : Rel
  left : Pos
  right : Pos
  deriving Repr, DecidableEq, BEq

inductive Atom where
  | low (i : Pos) | high (i : Pos) | test (key : Key)
  deriving DecidableEq

def lo : Base → Bool | .C | .G => true | _ => false
def hi : Base → Bool | .U | .G => true | _ => false

def relation (r : Rel) (x y u v : Bool) : Bool :=
  match r with
  | .pair => (x==u) && (y != v)
  | .same => (x==u) && (y==v)
  | .sameClass => x==u

def truth (w : Pos → Base) : Atom → Bool
  | .low i => lo (w i)
  | .high i => hi (w i)
  | .test ⟨r,i,j⟩ => relation r (lo (w i)) (hi (w i)) (lo (w j)) (hi (w j))

theorem pair_meaning (w : Pos → Base) (i j : Pos) :
    truth w (.test ⟨.pair,i,j⟩) = decide (w i = complement (w j)) := by
  simp only [truth]
  cases w i <;> cases w j <;> rfl

theorem same_meaning (w : Pos → Base) (i j : Pos) :
    truth w (.test ⟨.same,i,j⟩) = decide (w i = w j) := by
  simp only [truth]
  cases w i <;> cases w j <;> rfl

def lock (k : Key) (a b c d : Bool) : CNF.Clause Atom :=
  [(.low k.left, !a),(.high k.left,!b),(.low k.right,!c),(.high k.right,!d),
   (.test k, relation k.kind a b c d)]

def locks (k : Key) : CNF Atom :=
  [false,true].flatMap fun a => [false,true].flatMap fun b =>
    [false,true].flatMap fun c => [false,true].map fun d => lock k a b c d

theorem lock_true (w : Pos → Base) (k : Key) (a b c d : Bool) :
    (lock k a b c d).eval (truth w) = true := by
  rcases k with ⟨r,i,j⟩
  simp only [lock,CNF.Clause.eval_cons,CNF.Clause.eval_nil,truth]
  generalize lo (w i) = li
  generalize hi (w i) = hi'
  generalize lo (w j) = lj
  generalize hi (w j) = hj
  cases a <;> cases b <;> cases c <;> cases d <;> cases li <;>
    cases hi' <;> cases lj <;> cases hj <;> simp

theorem locks_true (w : Pos → Base) (ks : List Key) :
    CNF.eval (truth w) (ks.flatMap locks) = true := by
  simp only [CNF.eval,List.all_eq_true,List.mem_flatMap]
  rintro clause ⟨k,_,hc⟩
  simp only [locks,List.mem_flatMap,List.mem_map] at hc
  obtain ⟨a,_,b,_,c,_,d,_,rfl⟩ := hc
  exact lock_true ..

def pairLit (e : Edge) (b : Bool) : Literal Atom := (.test ⟨.pair,e.1,e.2⟩,b)
def sameLit (i j : Pos) (b : Bool) : Literal Atom := (.test ⟨.same,i,j⟩,b)
def classLit (i j : Pos) (b : Bool) : Literal Atom := (.test ⟨.sameClass,i,j⟩,b)

-- Each opener must equal site 6. Within-arm dots must equal that arm's tip.
-- Each tip belongs to the other complementary class.
def openings : List Pos := [6,7,8,9,37,38,39,40,68,69,70,71]
def branchDots : List Edge := [(10,12),(10,14),(10,16),(41,43),(41,45),(41,47),
    (72,74),(72,76),(72,78)]
def tips : List Pos := [10,41,72]

def failure : CNF.Clause Atom :=
  openings.map (fun i => sameLit 6 i false) ++
    branchDots.map (fun (i,j) => sameLit i j false) ++
    tips.map (fun j => classLit 6 j true)

def badClauses : CNF Atom :=
  [sameLit 10 41 true :: failure, sameLit 10 72 true :: failure]

/-- This is exactly the gate predicate on opening and dot positions. Target
    compatibility then fixes all closing letters as complements. -/
def Good (w : Pos → Base) : Prop := badClauses.eval (truth w) = false

theorem class_meaning (w : Pos → Base) (i j : Pos) :
    truth w (.test ⟨.sameClass,i,j⟩) = decide (lo (w i) = lo (w j)) := rfl

theorem good_iff (w : Pos → Base) : Good w ↔
    (∀ i ∈ openings, w 6 = w i) ∧
    (∀ e ∈ branchDots, w e.1 = w e.2) ∧
    (∀ j ∈ tips, lo (w 6) ≠ lo (w j)) ∧
    (w 10 ≠ w 41 ∨ w 10 ≠ w 72) := by
  have failure_ok : failure.eval (truth w) = false ↔
      (∀ i ∈ openings, w 6 = w i) ∧
      (∀ e ∈ branchDots, w e.1 = w e.2) ∧
      (∀ j ∈ tips, lo (w 6) ≠ lo (w j)) := by
    simp [failure,CNF.Clause.eval,List.any_append,List.any_map,List.any_eq_false,
      sameLit,same_meaning,classLit,class_meaning]
  simp only [Good,badClauses,CNF.eval_cons,CNF.eval_nil,Bool.and_true,
    CNF.Clause.eval_cons, sameLit, same_meaning]
  generalize hf : failure.eval (truth w) = x at *
  cases x <;> simp_all <;> grind

def skeleton (target : List Edge) (cuts : List (List Edge)) : CNF Atom :=
  target.map (fun e => [pairLit e true]) ++
    cuts.map (fun c => c.map (fun e => pairLit e false)) ++ badClauses

def keys (f : CNF Atom) : List Key :=
  ((f.flatMap id).filterMap fun (a,_) => match a with
    | .test k => some k
    | _ => none).eraseDups

def code : Atom → Nat
  | .low i => i.val
  | .high i => 93+i.val
  | .test ⟨r,i,j⟩ =>
    186 + 3*(93*i.val+j.val) + (match r with | .pair => 0 | .same => 1 | .sameClass => 2)

theorem code_injective {x y : Atom} (h : code x = code y) : x=y := by
  cases x with
  | low i =>
    cases y with
    | low j => exact congrArg _ (Fin.ext h)
    | high j => simp only [code] at h; omega
    | test k => cases k with | mk r a b => cases r <;> simp only [code] at h <;> omega
  | high i =>
    cases y with
    | high j => exact congrArg _ (Fin.ext (by simp only [code] at h; omega))
    | low j => simp only [code] at h; omega
    | test k => cases k with | mk r a b => cases r <;> simp only [code] at h <;> omega
  | test k =>
    rcases k with ⟨r,i,j⟩
    cases y with
    | high a => cases r <;> simp only [code] at h <;> omega
    | low a => cases r <;> simp only [code] at h <;> omega
    | test k' =>
      rcases k' with ⟨s,a,b⟩
      cases r <;> cases s <;> simp only [code] at h <;>
        first | omega | congr 2 <;> apply Fin.ext <;> omega

def formula (target : List Edge) (cuts : List (List Edge)) : CNF Nat :=
  let f := skeleton target cuts
  CNF.relabel code ((keys f).flatMap locks ++ f)

theorem good_of_unsat (target : List Edge) (cuts : List (List Edge))
    (unsat : (formula target cuts).Unsat) (w : Pos → Base)
    (compatible : ∀ e ∈ target, w e.1 = complement (w e.2))
    (avoids : ∀ c ∈ cuts, ∃ e ∈ c, w e.1 ≠ complement (w e.2)) : Good w := by
  classical
  let F := skeleton target cuts
  let all := (keys F).flatMap locks ++ F
  let assignment (n : Nat) : Bool := if h : ∃ x, code x = n then truth w h.choose else false
  have sem (x : Atom) : assignment (code x) = truth w x := by
    have hx : ∃ y, code y = code x := ⟨x,rfl⟩
    simp only [assignment,dif_pos hx]
    rw [code_injective hx.choose_spec]
  have uf := unsat assignment
  change CNF.eval assignment (CNF.relabel code all) = false at uf
  rw [CNF.eval_relabel] at uf
  have eqsem : assignment ∘ code = truth w := funext sem
  rw [eqsem] at uf
  have tgood : CNF.eval (truth w) (target.map (fun e => [pairLit e true])) = true := by
    simp [CNF.eval,List.all_eq_true,pairLit,pair_meaning]
    exact fun a b h => compatible (a,b) h
  have cgood : CNF.eval (truth w) (cuts.map (fun c => c.map (fun e => pairLit e false))) = true := by
    simp only [CNF.eval,List.all_map,List.all_eq_true,Function.comp_apply,CNF.Clause.eval,
        List.any_map,List.any_eq_true, pairLit,pair_meaning]
    simpa using avoids
  simpa [all,F,skeleton,Good,CNF.eval_append,locks_true,tgood,cgood] using uf

end RNA.GateCNF
#print axioms RNA.GateCNF.good_of_unsat
