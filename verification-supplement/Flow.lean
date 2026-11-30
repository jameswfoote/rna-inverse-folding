import Std

/-! Kernel-checked arithmetic and integral three-row allocation for the length
transfer. The three coordinates are indexed in ascending order of arm length.
The same coordinate relabeling is applied to row and opening-column sets. -/
namespace RNATransfer

inductive Mask | none | x | y | z | xy | xz | yz | xyz
  deriving DecidableEq, Repr

def sum (a b c : Int) : Mask → Int
  | .none => 0 | .x => a | .y => b | .z => c
  | .xy => a + b | .xz => a + c | .yz => b + c | .xyz => a+b+c

/-- All 64 source and representative subset comparisons. -/
theorem chamber (a b c m : Int) (I J : Mask)
    (ha : m ≤ a) (hb : m ≤ b-a) (hc : m ≤ c-b) (htri : m ≤ a+b-c)
    (hm : 0 < m) :
    (m ≤ sum a b c I - sum a b c J ∧
     300 ≤ sum 900 1500 2100 I - sum 900 1500 2100 J) ∨
    (sum a b c I - sum a b c J ≤ -m ∧
     sum 900 1500 2100 I - sum 900 1500 2100 J ≤ -300) ∨
    (sum a b c I = sum a b c J ∧
     sum 900 1500 2100 I = sum 900 1500 2100 J) := by
  cases I <;> cases J <;> simp [sum] <;> omega

/-- Every cut survives the one-way replacement. No bound on the original
heights or tip size other than the manuscript's separation hypothesis. -/
theorem cut_transfer (a b c t k U : Int) (I J : Mask)
    (ht : 1 ≤ t) (hk₀ : 0 ≤ k) (hk₃ : k ≤ 3)
    (ha : 10*t+1000 ≤ a) (hb : 10*t+1000 ≤ b-a)
    (hc : 10*t+1000 ≤ c-b) (htri : 10*t+1000 ≤ a+b-c)
    (hl : -115 ≤ U) (hu : U ≤ 437)
    (hcut : sum a b c I - sum a b c J - k*t ≤ U) :
    sum 900 1500 2100 I - sum 900 1500 2100 J - k*128 ≤ U := by
  have hcases := chamber a b c (10*t+1000) I J ha hb hc htri (by omega)
  have hk : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;>
    simp only [Int.zero_mul, Int.one_mul] at * <;>
    rcases hcases with h | h | h <;> omega

theorem unmatched_bounds (u a f t : Int) (hu : 2*f-6 ≤ u)
    (hv : u ≤ f+3*t+93) (ha : a ≤ u+57) :
    f ≤ 3*t+99 ∧ u ≤ 6*t+192 ∧ a ≤ 6*t+249 := by omega

theorem positive_excess (a b c ca cb cc : Int)
    (ha : 2*a ≤ 8+ca) (hb : 2*b ≤ 8+cb) (hc : 2*c ≤ 8+cc)
    (hcore : ca+cb+cc ≤ 57) : a+b+c ≤ 40 := by omega

theorem competitive_bounds (di dj dk pj pk f q : Int)
    (hj : dj ≤ pj) (hk : dk ≤ pk) (hneighbors : pj+pk ≤ 40)
    (hall : di+dj+dk ≤ 40) (hb : q ≤ 57)
    (hscore : 21 ≤ di+dj+dk-f+q) : f ≤ 76 ∧ f-76 ≤ di := by omega

theorem cut_constant_bounds (ci fi di aj ej : Int)
    (hc : 0 ≤ ci ∧ ci ≤ 57) (hf : 0 ≤ fi ∧ fi ≤ 152)
    (hd : -228 ≤ di ∧ di ≤ 40) (ha : 0 ≤ aj ∧ aj ≤ 57)
    (he : 0 ≤ ej ∧ ej ≤ 18) :
    -115 ≤ ci+fi-di-aj-ej ∧ ci+fi-di-aj-ej ≤ 437 := by omega

theorem cancel_cut (hi hj tips t ci fi di aj fromRows fromOutside : Int) :
    (hi + di - ci - fi - fromRows ≤
      hj + tips*t - aj - (fromRows + fromOutside)) ↔
    (hi - hj - tips*t ≤ ci + fi - di - aj - fromOutside) := by omega

theorem residual_nonneg (height delta core f total reserved : Int)
    (hh : 900 ≤ height) (hd : total-76 ≤ delta) (hc : core ≤ 57)
    (hf : f ≤ total) (hr : reserved ≤ 6) :
    761 ≤ height+delta-core-f-reserved := by omega

theorem column_nonneg (height core ropen rtip : Int)
    (hh : 900 ≤ height) (hc : core ≤ 57) (hr : ropen ≤ 3) (ht : rtip ≤ 3) :
    840 ≤ height-core-ropen ∧ 125 ≤ 128-rtip := by omega

theorem packing_invariant (old new delta savings : Int) :
    (2*(old+delta)-savings ≤ 2*old-1) ↔
    (2*(new+delta)-savings ≤ 2*new-1) := by omega

end RNATransfer
#print axioms RNATransfer.cut_transfer
