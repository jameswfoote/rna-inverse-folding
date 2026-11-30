import IntervalCertificate
import Mathlib.Tactic

/-! Soundness of the normalized upper bound and its two compression rules.
The input data and endpoint comparisons for the six instances are
checked separately by SixCertificate.cpp. -/
namespace RNA.CompressedCertificate
open RNA.Folding RNA.Certificate

/-- Difference of two affine row pieces on a shared endpoint residue class.
The variable x indexes successive positions of that residue. -/
theorem affine_corners {m b l x r threshold : ℤ} (lo : l ≤ x) (hi : x ≤ r)
    (left : threshold ≤ b+m*l) (right : threshold ≤ b+m*r) :
    threshold ≤ b+m*x := by
  by_cases inc : 0 ≤ m
  · have h := mul_le_mul_of_nonneg_left lo inc
    omega
  · have h := mul_le_mul_of_nonpos_left hi (by omega : m ≤ 0)
    omega

/-- Each row is piecewise affine on one residue class; its local parameter
is the quotient of the right endpoint by the common stride. -/
structure Piece where
  lo : ℤ
  hi : ℤ
  intercept : ℤ
  slope : ℤ

def Piece.atPoint (p : Piece) (x : ℤ) := p.intercept+p.slope*x

def Describes (pieces : List Piece) (row : ℤ → ℤ) (lo hi : ℤ) : Prop :=
  ∀ x, lo ≤ x → x ≤ hi → ∃ p∈pieces, p.lo≤x ∧ x≤p.hi ∧ row x=p.atPoint x

/-- Checking the two ends of every overlap suffices for an arbitrary
pair of affine partitions. Each overlap end belongs to one of the two
partitions, or to the endpoints of the requested interval. -/
theorem affine_partitions {P Q : ℤ → ℤ} {ps qs : List Piece} {l r c : ℤ}
    (parent : Describes ps P l r) (child : Describes qs Q l r)
    (checks : ∀ p ∈ ps, ∀ q ∈ qs,
      let a := max l (max p.lo q.lo)
      let b := min r (min p.hi q.hi)
      a≤b → q.atPoint a+c ≤ p.atPoint a ∧ q.atPoint b+c ≤ p.atPoint b) :
    ∀ x, l≤x → x≤r → Q x+c ≤ P x := by
  intro x lx xr
  obtain ⟨p,hp,pl,ph,pe⟩ := parent x lx xr
  obtain ⟨q,hq,ql,qh,qe⟩ := child x lx xr
  let a := max l (max p.lo q.lo)
  let b := min r (min p.hi q.hi)
  have ax : a≤x := max_le lx (max_le pl ql)
  have xb : x≤b := le_min xr (le_min ph qh)
  obtain ⟨ea,eb⟩ := checks p hp q hq (ax.trans xb)
  change q.atPoint a+c ≤ p.atPoint a at ea
  change q.atPoint b+c ≤ p.atPoint b at eb
  unfold Piece.atPoint at ea eb
  have h := affine_corners (m:=p.slope-q.slope) (b:=p.intercept-q.intercept)
    (threshold:=c) ax xb (by rw [sub_mul]; omega) (by rw [sub_mul]; omega)
  rw [qe,pe]
  unfold Piece.atPoint
  rw [sub_mul] at h
  omega

/-- All-dot trace score on the prefix before site i. -/
def dotPrefix (s : ℕ → Site) : ℕ → ℤ
  | 0 => 0
  | i+1 => dotPrefix s i + mismatch (s i) .dot

theorem dot_mono (s : ℕ → Site) : Monotone (dotPrefix s) := by
  apply monotone_nat_of_le_succ
  intro i
  simp [dotPrefix]

def gain (s : ℕ → Site) (B : ℕ) (D : ℕ → ℕ → ℤ) (i k : ℕ) : ℤ :=
  D (i+1) k + B + mismatch (s i) .op - mismatch (s i) .dot +
    mismatch (s k) .cl - mismatch (s k) .dot

def raw (s : ℕ → Site) (D : ℕ → ℕ → ℤ) (i len : ℕ) : ℕ :=
  (D i (i+len) + dotPrefix s (i+len) - dotPrefix s i).toNat

theorem raw_eq {s : ℕ → Site} {D : ℕ → ℕ → ℤ} (i len : ℕ) (h : 0 ≤ D i (i+len)) :
    (raw s D i len : ℤ) = D i (i+len) + dotPrefix s (i+len) - dotPrefix s i := by
  unfold raw
  apply Int.toNat_of_nonneg
  have := dot_mono s (show i ≤ i+len by omega)
  omega

theorem skip_chain {D : ℕ → ℕ → ℤ} {N a b j : ℕ}
    (skip : ∀ x y, x<y → y≤N → D (x+1) y ≤ D x y)
    (ab : a ≤ b) (bj : b ≤ j) (bounded : j ≤ N) : D b j ≤ D a j := by
  induction b, ab using Nat.le_induction with
  | base => rfl
  | succ k ak ih => exact (skip k j (by omega) bounded).trans (ih (by omega))

/-- Each compatible k has an earlier-or-equal retained q whose normalized
gain is no smaller and whose suffix inequality was verified. The adjacent
skip checks supply dominance for every later suffix. This condition implies
the *original*, unnormalized full interval checker. -/
theorem compressed_rows {s : ℕ → Site} {N B : ℕ} {D : ℕ → ℕ → ℤ}
    (nonnegative : ∀ i j, i ≤ j → j ≤ N → 0 ≤ D i j)
    (skip : ∀ i j, i < j → j ≤ N → D (i+1) j ≤ D i j)
    (records : ∀ i k, i < k → k < N → (s i).1 = complement (s k).1 →
      ∃ q, i < q ∧ q ≤ k ∧ gain s B D i k ≤ gain s B D i q ∧
        ∀ j, q < j → j ≤ N → gain s B D i q + D (q+1) j ≤ D i j) :
    ∀ i, i<N → rowOK N B s (raw s D) i = true := by
  intro i hi
  simp only [rowOK,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  intro len hl
  have endN : i+(len+1) ≤ N := by omega
  have big := raw_eq (s:=s) (D:=D) i (len+1) (nonnegative _ _ (by omega) endN)
  constructor
  · have small := raw_eq (s:=s) (D:=D) (i+1) len (nonnegative _ _ (by omega) (by omega))
    have free := skip i (i+(len+1)) (by omega) endN
    have same : i+1+len=i+(len+1) := by omega
    rw [same] at small
    have base : dotPrefix s (i+1) = dotPrefix s i + mismatch (s i) .dot := rfl
    omega
  · intro k hk wc
    obtain ⟨q,iq,qk,g,bound⟩ := records i (i+1+k) (by omega) (by omega) wc
    have last := bound (i+(len+1)) (by omega) endN
    have mono := skip_chain skip (show q+1 ≤ i+1+k+1 by omega)
      (show i+1+k+1 ≤ i+(len+1) by omega) endN
    have inner := raw_eq (s:=s) (D:=D) (i+1) k (nonnegative _ _ (by omega) (by omega))
    have outer := raw_eq (s:=s) (D:=D) (i+k+2) (len-k-1) (nonnegative _ _ (by omega) (by omega))
    have same : i+k+2+(len-k-1)=i+(len+1) := by omega
    have after : i+k+2=i+1+k+1 := by omega
    rw [same,after] at outer
    have atFirst : dotPrefix s (i+1) = dotPrefix s i + mismatch (s i) .dot := rfl
    have atLast : dotPrefix s (i+1+k+1) = dotPrefix s (i+1+k)+mismatch (s (i+1+k)) .dot := rfl
    unfold gain at g last
    rw [after]
    omega

#print axioms affine_partitions
#print axioms affine_corners
#print axioms compressed_rows
end RNA.CompressedCertificate
