import Construction
import Isolation
namespace RNA.ReductionSize
open RNA.Folding RNA.Construction
open WCIsolation (tip guard)

abbrev Edge (v : Nat) := Fin v × Fin v × Fin v
def Q (v m : Nat) := max 2 (v+m)
def extra (q : Nat) {v : Nat} (i : Fin v) :=
  (WCIsolation.arm q (i.val+1)).toNat - 1

def heights (q : Nat) {v : Nat} (e : Edge v) : Three :=
  (extra q e.1,extra q e.2.1,extra q e.2.2)

def build {v : Nat} (edges : List (Edge v)) : List Tok :=
  let q := Q v edges.length
  match edges with
  | [] => [.dot]
  | e :: tail => target (tip q).toNat (guard q).toNat (heights q e) (tail.map (heights q))

theorem positive_arm {q i : Nat} (hq : 2≤q) : 1≤WCIsolation.arm q (i+1) := by
  have hq' : (2:ℤ) ≤ q := by exact_mod_cast hq
  have hs := (WCIsolation.scale_inequalities q hq').2.2.2.1
  have p : 0 < WCIsolation.arm q ((i:ℤ)+1) := by
    unfold WCIsolation.arm WCIsolation.base
    positivity
  omega

theorem extra_correct (q : Nat) {v : Nat} (i : Fin v) (hq : 2≤q) :
    ((extra q i+1 : Nat) : ℤ) = WCIsolation.arm q (i.val+1) := by
  have := positive_arm (i:=i.val) hq
  unfold extra; omega

theorem height_bounded {v q : Nat} (hq : 2≤q) (hv : v≤q) (e : Edge v) :
    (heightSum (heights q e) : ℤ) ≤ 3*(2000000000000000*(q:ℤ)^5) := by
  have hh (i : Fin v) : ((extra q i : Nat):ℤ)+1 < 2000000000000000*(q:ℤ)^5 := by
    have hi := i.isLt
    have bound := WCIsolation.arm_size q ((i.val:ℤ)+1) (by exact_mod_cast hq) (by omega)
    have ex := extra_correct q i hq
    exact (by push_cast at ex; omega)
  have a := hh e.1; have b := hh e.2.1; have c := hh e.2.2
  simp [heightSum, heights]; omega

theorem sum_bounded {v q : Nat} (hq : 2≤q) (hv : v≤q) (es : List (Edge v)) :
    ((((es.map (heights q)).map heightSum).sum : Nat) : ℤ) ≤
    3*(es.length:ℤ)*(2000000000000000*(q:ℤ)^5) := by
  induction es with
  | nil => simp
  | cons e es ih =>
    have single := height_bounded hq hv e
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    nlinarith

theorem size_polynomial {v : Nat} (es : List (Edge v)) :
    ((build es).length : ℤ) < 20000000000000000*(Q v es.length:ℤ)^6 := by
  let q := Q v es.length
  have hq : 2≤q := Nat.le_max_left ..
  have hq' : (2:ℤ) ≤ q := by exact_mod_cast hq
  have hv : v≤q := Nat.le_trans (by omega : v≤v+es.length) (Nat.le_max_right ..)
  have hm : es.length≤q := Nat.le_trans (by omega : es.length≤v+es.length) (Nat.le_max_right ..)
  cases es with
  | nil =>
    change (1:ℤ) < 20000000000000000*(q:ℤ)^6
    have hpow : (1:ℤ) ≤ (q:ℤ)^6 := one_le_pow₀ (by omega)
    omega
  | cons e tail =>
    have sum := sum_bounded hq hv (e::tail)
    have hp := WCIsolation.output_size q (tail.length+1)
      (((heightSum (heights q e)+(tail.map (heights q) |>.map heightSum).sum):Nat):ℤ)
      hq' (by simp at hm; omega) (by simpa using sum)
    have ht := (WCIsolation.scale_inequalities q hq').2.2.1
    have hg : 0≤guard q := by unfold WCIsolation.guard; obtain ⟨a,b,_⟩ := WCIsolation.scale_inequalities q hq'; omega
    change ((target (tip q).toNat (guard q).toNat (heights q e) (tail.map (heights q))).length:ℤ) < _
    rw [(target_stats _ _ _ _).1]
    simp [Int.toNat_of_nonneg (by omega : 0≤tip q),Int.toNat_of_nonneg hg] at *
    exact hp

end RNA.ReductionSize
#print axioms RNA.ReductionSize.size_polynomial
