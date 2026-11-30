import Folding
namespace RNA.Certificate
open RNA.Folding

def span (site : Nat → Site) : Nat → Nat → List Site
  | _, 0 => []
  | i, n+1 => site i :: span site (i+1) n

@[simp] theorem span_length (s : Nat → Site) (i n : Nat) :
    (span s i n).length = n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => simp [span, ih]

theorem span_join (s : Nat → Site) (i n m : Nat) :
    span s i (n+m) = span s i n ++ span s (i+n) m := by
  induction n generalizing i with
  | zero => simp [span]
  | succ n ih =>
    rw [Nat.succ_add,span,ih]
    simp [span,Nat.add_comm,Nat.add_left_comm]

def rowOK (N B : Nat) (s : Nat → Site) (v : Nat → Nat → Nat) (i : Nat) : Bool :=
  (List.range (N-i)).all fun n =>
    decide (mismatch (s i) .dot + v (i+1) n ≤ v i (n+1)) &&
    (List.range n).all fun k =>
      let t := s (i+1+k)
      decide ((s i).1 = complement t.1 →
        B + mismatch (s i) .op + v (i+1) k + mismatch t .cl +
          v (i+k+2) (n-k-1) ≤ v i (n+1))

theorem bound {N B : Nat} {s : Nat → Site} {v : Nat → Nat → Nat}
    (checked : ∀ i, i<N → rowOK N B s v i = true)
    (h : Fold w ts k d) : ∀ i n, i+n≤N → w = span s i n → k*B+d ≤ v i n := by
  induction h with
  | empty =>
    intro i n hi he
    simp
  | @skip w ts k d x tail ih =>
    intro i n hi he
    cases n with
    | zero => simp [span] at he
    | succ n =>
      obtain ⟨rfl, tailEq⟩ := List.cons.inj he
      have hr := ih (i+1) n (by omega) tailEq
      have hc := checked i (by omega)
      simp only [rowOK, List.all_eq_true, List.mem_range, Bool.and_eq_true,
        decide_eq_true_eq] at hc
      have hs := (hc n (by omega)).1
      omega
  | @pair a u k d b v' k' d' x t hp inside outside ih₁ ih₂ =>
    intro i n hi he
    let l := a.length
    let r := b.length
    have hn : n = 1+(l+1+r) := by
      have := congrArg List.length he
      simp only [List.length_cons,List.length_append,span_length] at this
      dsimp [l,r]; omega
    have he' : x :: (a ++ t :: b) =
        s i :: (span s (i+1) l ++ s (i+1+l) :: span s (i+l+2) r) := by
      rw [he, show n = (l+(r+1))+1 by omega, span, span_join, span]
      rw [show i+1+l+1 = i+l+2 by omega]
    obtain ⟨rfl, tailEq⟩ := List.cons.inj he'
    have hsplit := List.append_inj tailEq (by simp [l])
    obtain ⟨rfl,hb⟩ := List.cons.inj hsplit.2
    have h₁ := ih₁ (i+1) l (by omega) hsplit.1
    have h₂ := ih₂ (i+l+2) r (by omega) hb
    have hc := checked i (by omega)
    simp only [rowOK, List.all_eq_true, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq] at hc
    have ht := (hc (l+1+r) (by omega)).2 l (by omega) hp
    have hr : l+1+r-l-1 = r := by omega
    rw [hr, show l+1+r+1=n by omega] at ht
    simp only [Nat.add_mul,Nat.one_mul]
    omega

end RNA.Certificate
#print axioms RNA.Certificate.bound
