import Geometry
import Folding

/-! A bridge from actual noncrossing matchings to the interval grammar used in the DP proof. -/
namespace RNA.GeometryBridge
open RNA.Geometry
open RNA.Folding

def slice {α : Type} (f : Nat → α) : Nat → Nat → List α
  | _, 0 => []
  | s, n+1 => f s :: slice f (s+1) n

private theorem slice_append {α : Type} (f : Nat → α) (s m n : Nat) :
    slice f s (m+n) = slice f s m ++ slice f (s+m) n := by
  induction m generalizing s with
  | zero => simp [slice]
  | succ m ih =>
    rw [Nat.succ_add, slice, slice, List.cons_append, ih]
    rw [show s+1+m = s+(m+1) by omega]

private theorem slice_split {α : Type} (f : Nat → α) {s j n : Nat}
    (lower : s < j) (upper : j < s + (n+1)) :
    slice f s (n+1) =
      f s :: (slice f (s+1) (j-(s+1)) ++ f j :: slice f (j+1) (s+n+1-(j+1))) := by
  rw [slice]
  apply congrArg (List.cons (f s))
  have len : n = (j-(s+1)) + ((s+n+1-(j+1))+1) := by omega
  conv => lhs; rw [len, slice_append, slice]
  rw [show s+1+(j-(s+1)) = j by omega]

noncomputable def symbol (M : RNA.Geometry.Folding) (i : Nat) : Tok := by
  classical
  exact if ∃ j, i < j ∧ M.edge i j then .op
    else if ∃ j, j < i ∧ M.edge i j then .cl else .dot

theorem symbol_left (M : RNA.Geometry.Folding) {a b : Nat} (lt : a < b) (e : M.edge a b) :
    symbol M a = .op := by
  classical
  simp [symbol, show ∃ j, a < j ∧ M.edge a j from ⟨b,lt,e⟩]

theorem symbol_right (M : RNA.Geometry.Folding) {a b : Nat} (lt : a < b) (e : M.edge a b) :
    symbol M b = .cl := by
  classical
  have none : ¬ ∃ j, b < j ∧ M.edge b j := by
    rintro ⟨j,hj,bj⟩
    have := M.uniquePartner (M.symm e) bj
    omega
  simp [symbol, none, show ∃ j, j < b ∧ M.edge b j from ⟨a,lt,M.symm e⟩]

theorem symbol_free (M : RNA.Geometry.Folding) {a : Nat} (free : ∀ j, ¬ M.edge a j) :
    symbol M a = .dot := by
  classical
  simp [symbol, free]

def ClosedOn (M : RNA.Geometry.Folding) (s n : Nat) : Prop :=
  ∀ {x y}, s ≤ x → x < s+n → M.edge x y → s ≤ y ∧ y < s+n

/-- All actual compatible noncrossing matchings admit the grammar's exact open/close/dot
    trace on any finite interval that is closed under taking partners. -/
theorem matching_has_parse (M : RNA.Geometry.Folding) (word : Nat → Site)
    (compatible : ∀ {a b}, M.edge a b → (word a).1 = complement (word b).1)
    (n s : Nat) (closed : ClosedOn M s n) :
    ∃ k d, Fold (slice word s n) (slice (symbol M) s n) k d := by
  induction n using Nat.strongRecOn generalizing s with
  | ind n ih =>
    cases n with
    | zero => exact ⟨0,0,.empty⟩
    | succ n =>
      by_cases used : ∃ j, M.edge s j
      · obtain ⟨j, sj⟩ := used
        obtain ⟨jl,ju⟩ := closed (Nat.le_refl s) (by omega) sj
        have lo : s < j := by
          have ne : s ≠ j := fun eq => M.irreflexive (eq ▸ sj)
          omega
        have inside : ClosedOn M (s+1) (j-(s+1)) := by
          intro x y xl xu xy
          obtain ⟨yl,yu⟩ := inside_closed M sj xy (show Between s j x from ⟨by omega, by omega⟩)
          exact ⟨by omega, by omega⟩
        have outside : ClosedOn M (j+1) (s+n+1-(j+1)) := by
          intro x y xl xu xy
          obtain ⟨yl,yu⟩ := closed (by omega) (by omega) xy
          have ns : y ≠ s := by
            rintro rfl
            have := M.uniquePartner (M.symm xy) sj
            omega
          have nj : y ≠ j := by
            rintro rfl
            have := M.uniquePartner (M.symm xy) (M.symm sj)
            omega
          have no : ¬ Between s j y := by
            intro hy
            obtain ⟨_,bad⟩ := inside_closed M sj (M.symm xy) hy
            omega
          unfold Between at no
          exact ⟨by omega, by omega⟩
        obtain ⟨k,d,inner⟩ := ih (j-(s+1)) (by omega) (s+1) inside
        obtain ⟨k',d',outer⟩ := ih (s+n+1-(j+1)) (by omega) (j+1) outside
        rw [slice_split word lo ju, slice_split (symbol M) lo ju, symbol_left M lo sj, symbol_right M lo sj]
        exact ⟨_,_, Fold.pair (word s) (word j) (compatible sj) inner outer⟩
      · have free : ∀ j, ¬ M.edge s j := fun j e => used ⟨j,e⟩
        have tail : ClosedOn M (s+1) n := by
          intro x y xl xu xy
          obtain ⟨yl,yu⟩ := closed (by omega) (by omega) xy
          have ne : s ≠ y := fun eq => free x (eq ▸ M.symm xy)
          exact ⟨by omega, by omega⟩
        obtain ⟨k,d,rest⟩ := ih n (by omega) (s+1) tail
        rw [slice, slice, symbol_free M free]
        exact ⟨_,_, Fold.skip (word s) rest⟩

/-- Each counted opener corresponds to exactly one matching pair. -/
theorem parse_pairs_eq_openers (parse : Fold w ts k d) : ts.count .op = k := by
  induction parse with
  | empty => rfl
  | skip s _ ih => simpa using ih
  | pair s t hp inside outside ih₁ ih₂ => simp [List.count_append, ih₁, ih₂]

/-- Geometry-level scores can be used in the certified interval-DP upper bound. -/
theorem matching_score_le_best (M : RNA.Geometry.Folding) (word : Nat → Site)
    (compatible : ∀ {a b}, M.edge a b → (word a).1 = complement (word b).1)
    (n s : Nat) (closed : ClosedOn M s n) (B : Nat) :
    ∃ d, Fold (slice word s n) (slice (symbol M) s n) ((slice (symbol M) s n).count .op) d ∧
      (slice (symbol M) s n).count .op * B + d ≤
       best B (slice word s n).length (slice word s n) := by
  obtain ⟨k,d,parse⟩ := matching_has_parse M word compatible n s closed
  rw [parse_pairs_eq_openers parse]
  exact ⟨d,parse,score_le_best B parse _ (Nat.le_refl _)⟩

end RNA.GeometryBridge

#print axioms RNA.GeometryBridge.matching_has_parse
#print axioms RNA.GeometryBridge.matching_score_le_best

namespace RNA.GeometryBridge
open RNA.Geometry
open RNA.Folding

def balance : List Tok → Int
  | [] => 0
  | .dot :: xs => balance xs
  | .op :: xs => 1 + balance xs
  | .cl :: xs => -1 + balance xs

private theorem balance_append (a b : List Tok) : balance (a++b) = balance a + balance b := by
  induction a with
  | nil => simp [balance]
  | cons x xs ih => cases x <;> simp [balance, ih] <;> omega

private theorem parse_balanced (f : Fold w ts k d) : balance ts = 0 := by
  induction f with
  | empty => rfl
  | skip s tail ih => exact ih
  | pair s t hp inside outside ih₁ ih₂ => simp [balance,balance_append,ih₁,ih₂]

private theorem prefix_nonnegative (f : Fold w ts k d) (i : Nat) : 0 ≤ balance (ts.take i) := by
  induction f generalizing i with
  | empty => simp [balance]
  | skip s tail ih =>
    cases i with
    | zero => simp [balance]
    | succ i => exact ih i
  | @pair a u k d b v k' d' s t hp inside outside ih₁ ih₂ =>
    cases i with
    | zero => simp [balance]
    | succ i =>
      simp only [List.take_succ_cons, balance]
      by_cases short : i ≤ u.length
      · rw [List.take_append_of_le_length short]
        have := ih₁ i
        omega
      · have sl : u.length ≤ i := by omega
        rw [List.take_append, List.take_of_length_le sl, balance_append, parse_balanced inside]
        rw [show i-u.length = (i-u.length-1)+1 by omega, List.take_succ_cons, balance]
        have := ih₂ (i-u.length-1)
        omega

private theorem slice_length {α : Type} (f : Nat → α) (s n : Nat) : (slice f s n).length = n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp [slice, ih]

private theorem take_slice {α : Type} (f : Nat → α) (s n i : Nat) (short : i ≤ n) :
    (slice f s n).take i = slice f s i := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le short
  rw [slice_append]
  exact List.take_left' (slice_length f s i)

private theorem slice_eq_iff {α : Type} (f g : Nat → α) (s n : Nat) :
    slice f s n = slice g s n ↔ ∀ i, s ≤ i → i < s+n → f i = g i := by
  induction n generalizing s with
  | zero => simp [slice]; omega
  | succ n ih =>
    simp only [slice,List.cons.injEq,ih]
    constructor
    · rintro ⟨atS,later⟩ i lo hi
      by_cases same : i = s
      · subst i; exact atS
      · exact later i (by omega) (by omega)
    · intro all
      exact ⟨all s (Nat.le_refl _) (by omega),fun i lo hi => all i (by omega) (by omega)⟩

private theorem chord_closed (M : RNA.Geometry.Folding) {a b : Nat} (ab : a < b) (e : M.edge a b) :
    ClosedOn M (a+1) (b-(a+1)) := by
  intro x y xl xu xy
  obtain ⟨yl,yu⟩ := inside_closed M e xy (show Between a b x from ⟨by omega,by omega⟩)
  exact ⟨by omega,by omega⟩

/-- When two words have the same bracket trace, their first return cannot occur at
    different sites. The proof uses balance of a shorter interior and prefix positivity
    of a longer interior. -/
private theorem no_shorter_return (M N : RNA.Geometry.Folding) (word : Nat → Site)
    (cm : ∀ {x y}, M.edge x y → (word x).1 = complement (word y).1)
    (cn : ∀ {x y}, N.edge x y → (word x).1 = complement (word y).1)
    {a b c : Nat} (ab : a < b) (bc : b < c) (em : M.edge a b) (en : N.edge a c)
    (agree : ∀ i, a < i → i ≤ b → symbol M i = symbol N i) : False := by
  obtain ⟨_,_,innerM⟩ := matching_has_parse M word cm _ _ (chord_closed M ab em)
  obtain ⟨_,_,innerN⟩ := matching_has_parse N word cn _ _ (chord_closed N (Nat.lt_trans ab bc) en)
  let m := b-(a+1)
  let n := c-(a+1)
  have prefixBound := prefix_nonnegative innerN (m+1)
  have le : m+1 ≤ n := by dsimp [m,n]; omega
  rw [take_slice (symbol N) (a+1) n (m+1) le] at prefixBound
  have eq := (slice_eq_iff (symbol M) (symbol N) (a+1) (m+1)).mpr
    (fun i lo hi => agree i (by omega) (by dsimp [m] at hi; omega))
  rw [←eq, slice_append] at prefixBound
  have pos : a+1+m=b := by dsimp [m]; omega
  rw [pos] at prefixBound
  have bal : balance (slice (symbol M) (a+1) m) = 0 := parse_balanced innerM
  simp [balance_append, slice, symbol_right M ab em, balance, bal] at prefixBound

private theorem symbol_op_iff (M : RNA.Geometry.Folding) (a : Nat) :
    symbol M a = .op ↔ ∃ b, a < b ∧ M.edge a b := by
  classical
  constructor
  · intro h
    by_cases right : ∃ b, a < b ∧ M.edge a b
    · exact right
    · unfold symbol at h; simp only [right, if_false] at h; split at h <;> contradiction
  · rintro ⟨b,ab,e⟩
    exact symbol_left M ab e

/-- On a closed interval the bracket tokens determine the actual unordered matching. -/
theorem trace_determines_matching (M N : RNA.Geometry.Folding) (word : Nat → Site)
    (cm : ∀ {x y}, M.edge x y → (word x).1 = complement (word y).1)
    (cn : ∀ {x y}, N.edge x y → (word x).1 = complement (word y).1)
    (s n : Nat) (mClosed : ClosedOn M s n) (nClosed : ClosedOn N s n)
    (same : slice (symbol M) s n = slice (symbol N) s n) :
    ∀ a b, s ≤ a → a < s+n → (M.edge a b ↔ N.edge a b) := by
  have sameAt := (slice_eq_iff (symbol M) (symbol N) s n).mp same
  have directed : ∀ (X Y : RNA.Geometry.Folding),
      (∀ {x y}, X.edge x y → (word x).1 = complement (word y).1) →
      (∀ {x y}, Y.edge x y → (word x).1 = complement (word y).1) →
      ClosedOn X s n → ClosedOn Y s n →
      (∀ i, s ≤ i → i < s+n → symbol X i = symbol Y i) →
      ∀ {a b}, s ≤ a → a < s+n → a < b → X.edge a b → Y.edge a b := by
    intro X Y cx cy xc yc eq a b lo hi ab edge
    have openY : symbol Y a = .op := (eq a lo hi).symm.trans (symbol_left X ab edge)
    obtain ⟨c,ac,other⟩ := (symbol_op_iff Y a).mp openY
    obtain ⟨_,ub⟩ := xc lo hi edge
    obtain ⟨_,uc⟩ := yc lo hi other
    by_cases bc : b < c
    · exact (no_shorter_return X Y word cx cy ab bc edge other
        (fun i ai ib => eq i (by omega) (by omega))).elim
    by_cases cb : c < b
    · exact (no_shorter_return Y X word cy cx ac cb other edge
        (fun i ai ic => (eq i (by omega) (by omega)).symm)).elim
    exact (show c = b by omega) ▸ other
  intro a b al ah
  have liftSide : ∀ (X Y : RNA.Geometry.Folding), ClosedOn X s n →
      (∀ {u v}, s ≤ u → u < s+n → u < v → X.edge u v → Y.edge u v) →
      X.edge a b → Y.edge a b := by
    intro X Y closed dir edge
    by_cases ab : a < b
    · exact dir al ah ab edge
    have ne : a ≠ b := fun eq => X.irreflexive (eq ▸ edge)
    obtain ⟨bl,bh⟩ := closed al ah edge
    exact Y.symm (dir bl bh (by omega) (X.symm edge))
  exact ⟨liftSide M N mClosed (directed M N cm cn mClosed nClosed sameAt),
         liftSide N M nClosed (directed N M cn cm nClosed mClosed (fun i l h => (sameAt i l h).symm))⟩

end RNA.GeometryBridge

#print axioms RNA.GeometryBridge.trace_determines_matching

namespace RNA.GeometryBridge
open RNA.Folding

/-- A successful weighted first-site DP test forces every actual competitive matching
    to have exactly the target's physical chords on the interval. The target annotation
    and score test are explicit assumptions, so this theorem applies also to independently
    checked finite instances. -/
theorem checked_score_forces_target (target rival : RNA.Geometry.Folding) (word : Nat → Site)
    (ct : ∀ {x y}, target.edge x y → (word x).1 = complement (word y).1)
    (cr : ∀ {x y}, rival.edge x y → (word x).1 = complement (word y).1)
    (s n B : Nat) (tc : ClosedOn target s n) (rc : ClosedOn rival s n)
    (tags : (slice word s n).map Prod.snd = slice (symbol target) s n)
    (test : best B (slice word s n).length (slice word s n) = (slice (symbol target) s n).count .op * B)
    (competitive : (slice (symbol target) s n).count .op ≤ (slice (symbol rival) s n).count .op) :
    ∀ a b, s ≤ a → a < s+n → (rival.edge a b ↔ target.edge a b) := by
  obtain ⟨d,parse,upper⟩ := matching_score_le_best rival word cr n s rc B
  rw [test] at upper
  have := Nat.mul_le_mul_right B competitive
  have zero : d = 0 := by omega
  have same := (trace_of_zero parse zero).trans tags
  exact trace_determines_matching rival target word cr ct s n rc tc same

end RNA.GeometryBridge

#print axioms RNA.GeometryBridge.checked_score_forces_target

namespace RNA.GeometryBridge
open RNA.Geometry
open RNA.Folding

/-- No chords have endpoints outside [l,r). Unlike closure, this excludes exterior edges. -/
def Confined (M : RNA.Geometry.Folding) (l r : Nat) : Prop :=
  ∀ {x y}, M.edge x y → l ≤ x ∧ x < r

def blank : RNA.Geometry.Folding where
  edge := fun _ _ => False
  symm := False.elim
  irreflexive := fun h => h
  uniquePartner := False.elim
  noAlternation := fun _ _ _ h => h.elim

private theorem ends_pair {p q a b c : Nat} (e : Ends p q a b) (f : Ends p q a c) : b=c := by
  unfold Ends at *
  omega

/-- Assemble an enclosing pair, an interior matching, and a disjoint suffix matching. -/
def assemble (M N : RNA.Geometry.Folding) (s j r : Nat) (lt : s < j)
    (m : Confined M (s+1) j) (n : Confined N (j+1) r) : RNA.Geometry.Folding where
  edge := fun a b => M.edge a b ∨ N.edge a b ∨ Ends s j a b
  symm := by
    rintro a b (e | e | e)
    · exact Or.inl (M.symm e)
    · exact Or.inr (Or.inl (N.symm e))
    · right; right; unfold Ends at *; omega
  irreflexive := by
    rintro a (e | e | e)
    · exact M.irreflexive e
    · exact N.irreflexive e
    · unfold Ends at e; omega
  uniquePartner := by
    rintro a b c (e | e | e) (f | f | f)
    · exact M.uniquePartner e f
    · have := m e; have := n f; omega
    · have := m e; unfold Ends at f; omega
    · have := n e; have := m f; omega
    · exact N.uniquePartner e f
    · have := n e; unfold Ends at f; omega
    · have := m f; unfold Ends at e; omega
    · have := n f; unfold Ends at e; omega
    · exact ends_pair e f
  noAlternation := by
    rintro a b c d ab bc cd (e | e | e) (f | f | f)
    · exact M.noAlternation ab bc cd e f
    · have := m (M.symm e); have := n f; omega
    · have := m e; have := m (M.symm e); unfold Ends at f; omega
    · have := n e; have := m f; omega
    · exact N.noAlternation ab bc cd e f
    · have := n e; unfold Ends at f; omega
    · have := m f; have := m (M.symm f); unfold Ends at e; omega
    · have := n f; unfold Ends at e; omega
    · unfold Ends at e f; omega

private theorem symbol_ext (M N : RNA.Geometry.Folding) (x : Nat) (rel : ∀ y, M.edge x y ↔ N.edge x y) :
    symbol M x = symbol N x := by
  classical
  simp only [symbol,rel]

private theorem assembled_trace_inner (M N : RNA.Geometry.Folding) {s j r : Nat} (lt : s<j)
    (m : Confined M (s+1) j) (n : Confined N (j+1) r) {i : Nat} (si : s<i) (ij : i<j) :
    symbol (assemble M N s j r lt m n) i = symbol M i := by
  apply symbol_ext
  intro y
  constructor
  · rintro (old | outside | outer)
    · exact old
    · have := n outside; omega
    · unfold Ends at outer; omega
  · exact Or.inl

private theorem assembled_trace_after (M N : RNA.Geometry.Folding) {s j r : Nat} (lt : s<j)
    (m : Confined M (s+1) j) (n : Confined N (j+1) r) {i : Nat} (ji : j<i) :
    symbol (assemble M N s j r lt m n) i = symbol N i := by
  apply symbol_ext
  intro y
  constructor
  · rintro (inside | old | outer)
    · have := m inside; omega
    · exact old
    · unfold Ends at outer; omega
  · exact fun e => Or.inr (Or.inl e)

private theorem comp_inv (b : Base) : complement (complement b) = b := by cases b <;> rfl

private theorem slice_surround {α : Type} (f : Nat → α) (s m n : Nat) :
    slice f s ((m+(n+1))+1) = f s :: (slice f (s+1) m ++ f (s+1+m) :: slice f ((s+1+m)+1) n) := by
  change f s :: slice f (s+1) (m+(n+1)) = _
  rw [slice_append f (s+1) m (n+1)]
  rfl

/-- Every certified parse is realized by physical, compatible, noncrossing chords with
    exactly that bracket trace, and has no edges outside its interval. -/
theorem parse_realizes_matching (parse : Fold w ts k d) (word : Nat → Site) (s : Nat)
    (input : slice word s w.length = w) :
    ∃ M : RNA.Geometry.Folding, Confined M s (s+w.length) ∧
      (∀ {a b}, M.edge a b → (word a).1 = complement (word b).1) ∧
      slice (symbol M) s w.length = ts := by
  induction parse generalizing s with
  | empty => exact ⟨blank,fun h => h.elim,fun h => h.elim,rfl⟩
  | @skip w ts k d t tail ih =>
    obtain ⟨head,rest⟩ := List.cons.inj input
    obtain ⟨M,m,cm,trace⟩ := ih (s+1) rest
    have zero : ∀ y, ¬ M.edge s y := by
      intro y e
      have := m e
      omega
    refine ⟨M,?_,cm,?_⟩
    · intro a b edge
      have := m edge
      simp only [List.length_cons]; omega
    · simp [slice,symbol_free M zero,trace]
  | @pair a u k d b v k' d' t t' hp inside outside ih₁ ih₂ =>
    simp only [List.length_append,List.length_cons, slice_surround] at input ⊢
    let j := s+1+a.length
    let r := j+1+b.length
    have lt : s<j := by dsimp [j]; omega
    obtain ⟨head,rests⟩ := List.cons.inj input
    have sizes : (slice word (s+1) a.length).length = a.length := slice_length _ _ _
    have split := List.append_inj rests sizes
    obtain ⟨close,after⟩ := List.cons.inj split.2
    obtain ⟨M,cm,validM,traceM⟩ := ih₁ (s+1) split.1
    obtain ⟨N,cn,validN,traceN⟩ := ih₂ (j+1) after
    let full := assemble M N s j r lt cm cn
    have rootEdge : full.edge s j := Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
    have validRoot : (word s).1 = complement (word j).1 := by change (word s).1 = complement (word (s+1+a.length)).1; rw [head,close,hp]
    have reverseRoot : (word j).1 = complement (word s).1 := by rw [validRoot,comp_inv]
    have traceI : slice (symbol full) (s+1) a.length = u := by
      apply Eq.trans _ traceM
      exact (slice_eq_iff _ _ _ _).mpr (fun i lo hi =>
        assembled_trace_inner M N lt cm cn (by omega) hi)
    have traceA : slice (symbol full) (j+1) b.length = v := by
      apply Eq.trans _ traceN
      exact (slice_eq_iff _ _ _ _).mpr (fun i lo _ => assembled_trace_after M N lt cm cn (by omega))
    refine ⟨full,?_,?_,?_⟩
    · rintro x y (e | e | e)
      · have := cm e; omega
      · have := cn e; dsimp [j] at *; omega
      · unfold Ends at e; dsimp [j] at *; omega
    · rintro x y (e | e | e)
      · exact validM e
      · exact validN e
      · rcases e with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact validRoot
        · exact reverseRoot
    · change symbol full s :: (slice (symbol full) (s+1) a.length ++
          symbol full j :: slice (symbol full) (j+1) b.length) = _
      rw [symbol_left full lt rootEdge,symbol_right full lt rootEdge,traceI,traceA]

end RNA.GeometryBridge

#print axioms RNA.GeometryBridge.parse_realizes_matching

namespace RNA.GeometryBridge
open RNA.Folding

def PhysicalDesign (word : Nat → Site) (s n p : Nat) (tags : List Tok) : Prop :=
  ∃ T : RNA.Geometry.Folding, Confined T s (s+n) ∧
    (∀ {a b}, T.edge a b → (word a).1 = complement (word b).1) ∧
    slice (symbol T) s n = tags ∧ (slice (symbol T) s n).count .op = p ∧
    ∀ N : RNA.Geometry.Folding, Confined N s (s+n) →
      (∀ {a b}, N.edge a b → (word a).1 = complement (word b).1) →
      p ≤ (slice (symbol N) s n).count .op → ∀ a b, N.edge a b ↔ T.edge a b

private theorem confined_closed {M : RNA.Geometry.Folding} {s n : Nat}
    (confined : Confined M s (s+n)) : ClosedOn M s n := fun _ _ edge => confined (M.symm edge)

/-- A fold-level certificate translates into existence and uniqueness of a physical matching,
    without requiring a proposed physical target as an additional premise. -/
theorem certified_physical_design (word : Nat → Site) (s : Nat) (w : List Site) (p : Nat)
    (input : slice word s w.length = w)
    (certificate : Fold w (w.map Prod.snd) p 0 ∧
      ∀ ts k d, Fold w ts k d → ts ≠ w.map Prod.snd → k < p) :
    PhysicalDesign word s w.length p (w.map Prod.snd) := by
  obtain ⟨target,tc,ct,tags⟩ := parse_realizes_matching certificate.1 word s input
  have count := parse_pairs_eq_openers certificate.1
  refine ⟨target,tc,ct,tags,tags ▸ count,?_⟩
  intro rival rc cr competitive
  obtain ⟨k,d,parse⟩ := matching_has_parse rival word cr _ _ (confined_closed rc)
  have rk := parse_pairs_eq_openers parse
  rw [input] at parse
  have same : slice (symbol rival) s w.length = w.map Prod.snd := by
    by_cases agree : slice (symbol rival) s w.length = w.map Prod.snd
    · exact agree
    · have := certificate.2 _ _ _ parse agree
      omega
  have eq := trace_determines_matching rival target word cr ct s w.length (confined_closed rc)
    (confined_closed tc) (same.trans tags.symm)
  intro a b
  by_cases inRange : s ≤ a ∧ a < s+w.length
  · exact eq a b inRange.1 inRange.2
  · exact ⟨fun e => (inRange (rc e)).elim, fun e => (inRange (tc e)).elim⟩

end RNA.GeometryBridge

#print axioms RNA.GeometryBridge.certified_physical_design
