import Mathlib.Tactic

/-! Rank, counting and parameter lemmas for the separator construction.
    Counts are embedded in ℤ in algebraic identities. H is represented by its
    double so half-integral values cause no rounding. Ranks are zero-based. -/
namespace WCIsolation

/-- On the first s entries, strictly increasing ranks advance at least one per step. -/
theorem rank_walk (f : ℕ → ℕ) (s : ℕ) (step : ∀ k, k + 1 < s → f k < f (k + 1))
    (i d : ℕ) (h : i + d < s) : f i + d ≤ f (i + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have hd := ih (by omega)
    have hs := step (i + d) (by omega)
    exact Nat.le_trans (Nat.succ_le_succ hd) hs

/-- If s surviving ranks are drawn in order from [0,N), the rank of the k-th
    survivor differs from k by at most the total deletion budget. -/
theorem survivor_window (f : ℕ → ℕ) (s N J k : ℕ)
    (step : ∀ t, t + 1 < s → f t < f (t + 1))
    (bound : ∀ t, t < s → f t < N) (deleted : N ≤ s + J) (hk : k < s) :
    k ≤ f k ∧ f k ≤ k + J := by
  have low := rank_walk f s step 0 k (by omega)
  simp only [Nat.zero_add] at low
  let d := s - 1 - k
  have heq : k + d = s - 1 := by dsimp [d]; omega
  have hi := rank_walk f s step k d (by omega)
  have hb := bound (k + d) (by omega)
  omega

/-- Noncrossing contacts across separated lists have opposite linear orders.
    f k is the forward endpoint's rank. g k is the return endpoint's *reverse*
    rank; its physical coordinate on a collapsed spine is 2*N-1-g k.
    The hypothesis forbids the first alternating order on successive contacts. -/
theorem return_steps (f g : ℕ → ℕ) (s N : ℕ)
    (fBound : ∀ k, k < s → f k < N) (gBound : ∀ k, k < s → g k < N)
    (step : ∀ k, k + 1 < s → f k < f (k + 1))
    (unique : ∀ k, k + 1 < s → g k ≠ g (k+1))
    (noncross : ∀ k, k + 1 < s →
      ¬ (f k < f (k+1) ∧ f (k+1) < 2*N-1-g k ∧
          2*N-1-g k < 2*N-1-g (k+1))) :
    ∀ k, k+1 < s → g k < g (k+1) := by
  intro k hk
  have h1 := fBound (k+1) hk
  have h2 := gBound k (by omega)
  have h3 := gBound (k+1) hk
  have h4 := step k hk
  have h5 := unique k hk
  have h6 := noncross k hk
  omega

/-- A matching contact lies wholly in each corresponding run [lo,lo+L).
    Both increasing survivor lists are indexed by the same physical contacts.
    The proof actually needs only J<L, which follows from the paper's bound. -/
theorem run_anchor (f g : ℕ → ℕ) (s N lo L J : ℕ)
    (fStep : ∀ k, k+1 < s → f k < f (k+1))
    (gStep : ∀ k, k+1 < s → g k < g (k+1))
    (fBound : ∀ k, k < s → f k < N) (gBound : ∀ k, k < s → g k < N)
    (deleted : N ≤ s + J) (run : lo + L ≤ N) (wide : J < L) :
    ∃ k < s, lo ≤ f k ∧ f k < lo+L ∧ lo ≤ g k ∧ g k < lo+L := by
  have hk : lo < s := by omega
  obtain ⟨hf, hf'⟩ := survivor_window f s N J lo fStep fBound deleted hk
  obtain ⟨hg, hg'⟩ := survivor_window g s N J lo gStep gBound deleted hk
  exact ⟨lo, hk, hf, by omega, hg, by omega⟩

/-- A noncrossing perfect bijection of two consecutive runs is forced:
    once all K contacts are present, matched ranks are exactly equal. -/
theorem full_ranks (f g : ℕ → ℕ) (K : ℕ)
    (fStep : ∀ k, k+1 < K → f k < f (k+1))
    (gStep : ∀ k, k+1 < K → g k < g (k+1))
    (fBound : ∀ k, k < K → f k < K) (gBound : ∀ k, k < K → g k < K) :
    ∀ k < K, f k = k ∧ g k = k := by
  intro k hk
  have h1 := survivor_window f K K 0 k fStep fBound (by omega) hk
  have h2 := survivor_window g K K 0 k gStep gBound (by omega) hk
  omega

/-- The first score comparison bounds unmatched A/U counts, including the
    U correction when the target has unmatched A and U. -/
theorem height_budget (dA dU F B₀ a u t₀ o : ℤ)
    (charged : 2*F - B₀ ≤ dA) (score : dA ≤ a+F+t₀+o)
    (imbalance : dU = dA+u-a) (ha : 0 ≤ a) (hu : 0 ≤ u) :
    dA ≤ 2*(a+t₀+o)+B₀+u ∧ dU ≤ 2*(a+t₀+o)+B₀+u := by omega

/-- In the second round the input is the trapped-site lower bound and the
    decomposition of competitive matching score, with all counts doubled. -/
theorem separator_budget (dA dout F T Y V B a b y e : ℤ)
    (charged : dout+2*F+T+Y-B ≤ dA) (ported : y ≤ Y+e)
    (score : 0 ≤ 2*(a-dA+F+T)+b+y-V) :
    2*dout+2*F+Y+V ≤ 2*a+b+e+2*B := by omega

/-- The budget bounds the number of missing spine-to-spine contacts and
    forces at least one sentinel A to be matched in every length-K run. -/
theorem missing_bounds (dout F Y V e H₂ K missing sentinelFree : ℤ)
    (nonneg : 0 ≤ dout ∧ 0 ≤ F ∧ 0 ≤ Y ∧ 0 ≤ V)
    (budget : 2*dout+2*F+Y+V ≤ H₂) (tall : H₂ < 2*K)
    (old : missing ≤ V+Y+e) (sentinels : sentinelFree ≤ dout) :
    missing ≤ H₂+e ∧ sentinelFree < K := by omega

def scaleK (q : ℤ) := 100000*q^2
def scaleL (q : ℤ) := 100*scaleK q
def tip (q : ℤ) := 1000*q*scaleL q
def spacing (q : ℤ) := 10000*q*(tip q+scaleL q+scaleK q+100)
def base (q : ℤ) := 10*q*spacing q+1000
def arm (q i : ℤ) := base q+i*spacing q
def guard (q : ℤ) := 2*scaleL q+scaleK q
def offset (q : ℤ) := q*scaleK q+61*q

/-- Exact constants used in the explicit dot-bracket construction. -/
theorem scale_inequalities (q : ℤ) (hq : 2 ≤ q) :
    0 < scaleK q ∧ 0 < scaleL q ∧ 0 < tip q ∧ 0 < spacing q ∧
    10*tip q+1000 < spacing q ∧
    122*q+30*q^2 < scaleK q ∧ 3*(305*q+60*q^2)+1 < scaleL q ∧
    6*q*tip q+8*q*scaleL q+9*q^2+2*q*scaleK q+427*q < spacing q ∧
    23*q+guard q*q < tip q ∧ 10*tip q+1000 < base q-q*spacing q ∧
    base q+q*spacing q < 2000000000000000*q^5 ∧
    9*q*(2000000000000000*q^5)+3*q*tip q+58*q+2*guard q*q <
      20000000000000000*q^6 := by
  let x := q-2
  have hx : 0 ≤ x := by dsimp [x]; omega
  have heq : q = x+2 := by dsimp [x]; ring
  rw [heq]
  unfold base spacing guard tip scaleL scaleK
  repeat' constructor
  all_goals apply sub_pos.mp; ring_nf; positivity

/-- The exact finite six-ordering transfer margin at all triples of vertex
    indices, without any fixed upper length cutoff. -/
theorem local_margins (q i j k : ℤ) (hq : 2 ≤ q)
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (hk : k ≤ q) :
    10*tip q+1000 ≤ arm q i ∧ 10*tip q+1000 ≤ arm q j-arm q i ∧
    10*tip q+1000 ≤ arm q k-arm q j ∧
    10*tip q+1000 ≤ arm q i+arm q j-arm q k := by
  obtain ⟨_,_,_,hd,hm,_,_,_,_,hb,_,_⟩ := scale_inequalities q hq
  have h1 := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ j-i by omega) hd.le
  have h2 := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ k-j by omega) hd.le
  have h3 := mul_le_mul_of_nonneg_right hk hd.le
  have h4 := mul_nonneg (show 0 ≤ i by omega) hd.le
  have h5 := mul_nonneg (show 0 ≤ j by omega) hd.le
  have h6 := mul_nonneg (show 0 ≤ q by omega) hd.le
  unfold arm
  simp only [sub_mul, one_mul] at h1 h2
  omega

/-- The global assembly's source bounds imply both W separation and enough
    slack for the sentinel and the flank-width conditions.
    p,r,t₀,o,e,a,b,u are the counts as defined in the paper. -/
theorem global_budget (q p r t₀ o e a b u : ℤ) (hq : 2 ≤ q)
    (hp : 0 ≤ p ∧ p ≤ 3*q) (hr : 0 ≤ r ∧ r ≤ 4*q)
    (ht : t₀ ≤ 3*q*tip q) (ho : o ≤ 4*q*scaleL q+61*q)
    (he : e ≤ 61*q) (ha : a ≤ 61*q) (hb : b ≤ 61*q) (hu : u ≤ 61*q) :
    let B₀ := p*(p-1)
    let W := 2*(a+t₀+o)+B₀+u
    let B := B₀+p^2+p*r
    let H₂ := 2*a+b+e+2*B
    let J := H₂+e
    W+2*offset q < spacing q ∧ H₂ < 2*scaleK q ∧ 3*J+1 < scaleL q := by
  dsimp only
  obtain ⟨_,_,_,_,_,hK,hL,hD,_,_,_,_⟩ := scale_inequalities q hq
  obtain ⟨p0,p1⟩ := hp
  obtain ⟨r0,r1⟩ := hr
  have p2 := mul_le_mul p1 p1 p0 (by omega : (0:ℤ) ≤ 3*q)
  have pr := mul_le_mul p1 r1 r0 (by omega : (0:ℤ) ≤ 3*q)
  unfold offset
  constructor
  · nlinarith
  constructor <;> nlinarith

/-- A compatible terminal pair across distinct vertex indices cannot be close
    in height if each terminal is within Ω of its prescribed negative arm height.
    Sufficient spacing has both signed orientations, by exchanging i,j. -/
theorem terminal_separation (q i j left right W : ℤ) (hq : 2 ≤ q)
    (hij : i < j)
    (hL : -arm q i-offset q ≤ left)
    (hR : right ≤ -arm q j+offset q)
    (hW : W+2*offset q < spacing q) : W < left-right := by
  have hd := (scale_inequalities q hq).2.2.2.1
  have h := mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ j-i by omega) hd.le
  simp only [sub_mul, one_mul] at h
  unfold arm at *
  omega

/-- A terminal is separated from all spine heights under the prescribed offset. -/
theorem spine_separation (q i terminal spine W : ℤ) (hq : 2 ≤ q) (hi : 1 ≤ i)
    (hterm : terminal ≤ -arm q i+offset q) (hspine : -offset q ≤ spine)
    (hW : W+2*offset q < spacing q) : W < spine-terminal := by
  obtain ⟨_,_,ht,hd,_,_,_,_,_,hb,_,_⟩ := scale_inequalities q hq
  have h1 := mul_le_mul_of_nonneg_right hi hd.le
  have h2 := mul_nonneg (show 0 ≤ q by omega) hd.le
  simp only [one_mul] at h1
  unfold arm at hterm
  omega

/-- Nonsignal edge count is strictly cheaper than the inconsistent-vertex exchange. -/
theorem nonsignal_cost (q m : ℤ) (hq : 2 ≤ q) (hm : m ≤ q) :
    23*m + guard q*(m-1) < tip q := by
  obtain ⟨hK,hL,_,_,_,_,_,_,hcost,_,_,_⟩ := scale_inequalities q hq
  have hE : 0 ≤ guard q := by unfold guard; omega
  have h := mul_le_mul_of_nonneg_left (show m-1 ≤ q by omega) hE
  omega

/-- Explicit constant bound for a clause arm and the whole expanded target. -/
theorem arm_size (q i : ℤ) (hq : 2 ≤ q) (hi : i ≤ q) :
    arm q i < 2000000000000000*q^5 := by
  obtain ⟨_,_,_,hd,_,_,_,_,_,_,hb,_⟩ := scale_inequalities q hq
  have h := mul_le_mul_of_nonneg_right hi hd.le
  unfold arm
  omega

theorem output_size (q m armSum : ℤ) (hq : 2 ≤ q) (hm : m ≤ q)
    (hsum : armSum ≤ 3*m*(2000000000000000*q^5)) :
    3*armSum+3*m*tip q+58*m+2*guard q*(m-1) < 20000000000000000*q^6 := by
  obtain ⟨hK,hL,ht,_,_,_,_,_,_,_,_,hsize⟩ := scale_inequalities q hq
  have hE : 0 ≤ guard q := by unfold guard; omega
  have hq0 : 0 ≤ q := by omega
  have h1 := mul_le_mul_of_nonneg_right hm (show 0 ≤ 2000000000000000*q^5 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hm ht.le
  have h3 := mul_le_mul_of_nonneg_left (show m-1 ≤ q by omega) hE
  nlinarith

#print axioms run_anchor
#print axioms separator_budget
#print axioms global_budget
#print axioms local_margins
#print axioms output_size

end WCIsolation
