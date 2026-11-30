import Construction
namespace RNA.ClauseBlocks
open RNA.Folding

inductive ArmId where | first | second | third deriving DecidableEq, Repr
inductive Dot where | C | G deriving DecidableEq
def dotBase : Dot → Base | .C => .C | .G => .G
def marker : ArmId → Dot | .first | .second => .C | .third => .G

def pre : ArmId → List Base
  | .first => [.A,.A,.C,.A,.C,.C] | .second => [.C,.C,.C,.A,.C,.C]
  | .third => [.U,.G,.G,.A,.G,.G]
def post : ArmId → List Base
  | .first => [.C,.U,.U,.G,.U,.G,.A,.G,.A,.G,.G,.U,.U]
  | .second => [.C,.U,.U,.G,.U,.G,.A,.G,.A,.G,.G,.G,.G]
  | .third => [.G,.U,.U,.C,.U,.C,.A,.C,.A,.C,.C,.C,.A]

/-- Block locations are list indices; the same kind can occur at multiple indices. -/
inductive Block where
  | core (s : Site) | opening | terminal (d : Dot) | returning (d : Dot)
  deriving DecidableEq

def profile : Block → List Site
  | .core s => [s] | .opening => [(.A,.op)] | .terminal d => [(dotBase d,.dot)]
  | .returning d => [(.U,.cl),(dotBase d,.dot)]

def tailRod (d : Dot) : Nat → List Site
  | 0 => [(.U,.cl)]
  | k+1 => (.U,.cl) :: (dotBase d,.dot) :: tailRod d k

/-- extra is one less than the positive height. All size parameters are independent. -/
def contents (extra t : Nat) : Block → List Site
  | .core s => [s] | .opening => List.replicate (extra+1) (.A,.op)
  | .terminal d => List.replicate t (dotBase d,.dot)
  | .returning d => tailRod d extra

def blocks (i : ArmId) : List Block :=
  ((pre i).zip Construction.front).map .core ++ [.opening,.terminal (marker i),.returning (marker i)] ++
    ((post i).zip Construction.back).map .core

def branchWord (i : ArmId) (extra t : Nat) := (blocks i).flatMap (contents extra t)

theorem tail_tokens (d : Dot) (n : Nat) : (tailRod d n).map Prod.snd =
    Construction.filler n ++ [.cl] := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tailRod,Construction.filler,ih]

theorem branch_target (i : ArmId) (extra t : Nat) :
    (branchWord i extra t).map Prod.snd = Construction.branch extra t := by
  have before : (((pre i).zip Construction.front).map Prod.snd) = Construction.front := by cases i <;> decide
  have after' : (((post i).zip Construction.back).map Prod.snd) = Construction.back := by cases i <;> decide
  have cores (xs : List Site) : (xs.map Block.core).flatMap (contents extra t) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [contents,ih]
  simp [branchWord,blocks,cores,contents,Construction.branch,Construction.arm,tail_tokens,
    List.map_append,List.append_assoc, before,after']

theorem core_count (i : ArmId) : ((pre i).zip Construction.front).length +
    ((post i).zip Construction.back).length = 19 := by cases i <;> decide

theorem profile_mem (s : Site) (b : Block) (k t : Nat) : s ∈ contents k t b → s ∈ profile b := by
  cases b with
  | core => exact id
  | opening => simp [contents,profile,List.mem_replicate]
  | terminal => simp [contents,profile,List.mem_replicate]
  | returning d =>
    intro hs
    induction k with
    | zero => simp [contents,tailRod] at hs; simp [profile,hs]
    | succ k ih =>
      simp only [contents,tailRod,List.mem_cons] at hs
      rcases hs with h|h|h
      · simp [profile,h]
      · simp [profile,h]
      · exact ih h

/-- Between any two blocks the requested letters AND target tokens are fixed by
    compatibility. Therefore a positive dot group stays a dot group when rebuilt. -/
theorem unique_group_sites (a b : Block) (s t u v : Site)
    (hs : s ∈ profile a) (ht : t ∈ profile b) (hu : u ∈ profile a) (hv : v ∈ profile b)
    (hst : s.1 = complement t.1) (huv : u.1 = complement v.1) : s = u ∧ t = v := by
  have cinj {x y : Base} (h : complement x = complement y) : x=y := by
    cases x <;> cases y <;> simp_all [complement]
  rcases a with x | _ | (_|_) | (_|_) <;> rcases b with z | _ | (_|_) | (_|_) <;>
    simp only [profile,List.mem_cons,dotBase] at hs ht hu hv <;>
    grind [complement]

theorem marked_group_persists (a b : Block) (s t u v : Site) (k l t₁ k' l' t₂ : Nat)
    (hs : s ∈ contents k t₁ a) (ht : t ∈ contents l t₁ b)
    (hu : u ∈ contents k' t₂ a) (hv : v ∈ contents l' t₂ b)
    (hst : s.1 = complement t.1) (huv : u.1 = complement v.1)
    (marked : s.2 = .dot ∨ t.2 = .dot) : u.2 = .dot ∨ v.2 = .dot := by
  obtain ⟨rfl,rfl⟩ := unique_group_sites a b s t u v
    (profile_mem _ _ _ _ hs) (profile_mem _ _ _ _ ht)
    (profile_mem _ _ _ _ hu) (profile_mem _ _ _ _ hv) hst huv
  exact marked

theorem no_internal (b : Block) {s t : Site} (hs : s ∈ profile b) (ht : t ∈ profile b) :
    s.1 ≠ complement t.1 := by
  rcases b with ⟨(_|_|_|_),u⟩ | _ | (_|_) | (_|_) <;>
    simp [profile,dotBase] at hs ht <;> grind [complement]

def step (s : Site) : Int := match s.1 with | .A => 1 | .U => -1 | _ => 0
def height (w : List Site) := (w.map step).sum
@[simp] theorem height_join (a b : List Site) : height (a++b)=height a+height b := by
  induction a with
  | nil => simp [height]
  | cons x xs ih =>
    change step x + height (xs++b) = (step x + height xs) + height b
    rw [ih,Int.add_assoc]

theorem constant_height (s : Site) (n : Nat) : height (List.replicate n s) = n*step s := by
  induction n with
  | zero => simp [height]
  | succ n ih => simp [height,List.replicate_succ] at ih ⊢; rw [ih,Int.add_mul]; omega

theorem returning_height (d : Dot) (k : Nat) : height (tailRod d k) = -((k:Int)+1) := by
  induction k with
  | zero => cases d <;> decide
  | succ k ih =>
    change step (.U,.cl) + (step (dotBase d,.dot) + height (tailRod d k)) = _
    cases d <;> simp [step,dotBase,ih] <;> omega

theorem actual_decomposition (i : ArmId) (k t : Nat) : branchWord i k t =
    (pre i).zip Construction.front ++ List.replicate (k+1) (.A,.op) ++
    List.replicate t (dotBase (marker i),.dot) ++ tailRod (marker i) k ++
    (post i).zip Construction.back := by
  have cores (xs : List Site) : (xs.map Block.core).flatMap (contents k t) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [contents,ih]
  simp [branchWord,blocks,contents,cores,List.append_assoc]

/-- Every *whole printed branch* has zero A/U imbalance for all size parameters. -/
theorem branch_neutral (i : ArmId) (k t : Nat) : height (branchWord i k t)=0 := by
  rw [actual_decomposition]
  simp only [height_join,constant_height,returning_height]
  cases i <;> simp [pre,post,Construction.front,Construction.back,height,step,marker,dotBase] <;> omega

/-- Prefix ending just before the (j+1)-st terminal. Earlier whole branches add zero.
    The core offsets are exactly 3, 1 and 0 in the three respective branches. -/
theorem actual_terminal_height (i : ArmId) (k j : Nat) :
    height ((pre i).zip Construction.front ++ List.replicate (k+1) (.A,.op) ++
      List.replicate j (dotBase (marker i),.dot)) =
        ((k:Int)+1) + (match i with | .first => 3 | .second => 1 | .third => 0) := by
  simp only [height_join,constant_height]
  cases i <;> simp [pre,Construction.front,height,step,marker,dotBase] <;> omega

end RNA.ClauseBlocks
#print axioms RNA.ClauseBlocks.branch_target
#print axioms RNA.ClauseBlocks.marked_group_persists
#print axioms RNA.ClauseBlocks.branch_neutral
#print axioms RNA.ClauseBlocks.actual_terminal_height
