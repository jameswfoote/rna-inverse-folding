import Std

/-!
Endpoint geometry for the Watson–Crick inverse-folding manuscript.
Sites are natural numbers in backbone order. A finite instance embeds by restriction.
All statements are about actual chords, without assuming an embedding in the plane.
-/
namespace RNA.Geometry

/-- Undirected matching on sites. The last field forbids strictly alternating endpoints. -/
structure Folding where
  edge : Nat → Nat → Prop
  symm : ∀ {a b}, edge a b → edge b a
  irreflexive : ∀ {a}, ¬ edge a a
  uniquePartner : ∀ {a b c}, edge a b → edge a c → b = c
  noAlternation : ∀ {a b c d}, a < b → b < c → c < d → edge a c → edge b d → False

def Between (a b x : Nat) : Prop := a < x ∧ x < b

/-- The open interval cut off by a matching chord is closed under taking partners. -/
theorem inside_closed (M : Folding) {a b x y : Nat}
    (ab : M.edge a b) (xy : M.edge x y) (hin : Between a b x) : Between a b y := by
  obtain ⟨hax, hxb⟩ := hin
  have ya : y ≠ a := by
    rintro rfl
    have := M.uniquePartner (M.symm xy) ab
    omega
  have yb : y ≠ b := by
    rintro rfl
    have := M.uniquePartner (M.symm xy) (M.symm ab)
    omega
  have n₁ : ¬ y < a := by
    intro h
    exact M.noAlternation h hax hxb (M.symm xy) ab
  have n₂ : ¬ b < y := by
    intro h
    exact M.noAlternation hax hxb h ab xy
  exact ⟨by omega, by omega⟩

/-- Between two nested contacts, a partner lies on one of the intervening arcs. -/
theorem lens (M : Folding) {a b c d x y : Nat} (hab : a < b) (hbc : b < c)
    (hcd : c < d) (outer : M.edge a d) (inner : M.edge b c)
    (site : Between a b x ∨ Between c d x) (xy : M.edge x y) :
    Between a b y ∨ Between c d y := by
  have houter : Between a d x := by
    rcases site with ⟨_, _⟩ | ⟨_, _⟩ <;> constructor <;> omega
  obtain ⟨ay, yd⟩ := inside_closed M outer xy houter
  have outside : ¬ Between b c y := by
    intro h
    have hx := inside_closed M inner (M.symm xy) h
    rcases site with ⟨_, _⟩ | ⟨_, _⟩ <;> unfold Between at hx <;> omega
  have yb : y ≠ b := by
    rintro rfl
    have := M.uniquePartner (M.symm xy) inner
    rcases site with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  have yc : y ≠ c := by
    rintro rfl
    have := M.uniquePartner (M.symm xy) (M.symm inner)
    rcases site with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  unfold Between at outside ⊢
  omega

/-- A monotone block identifier specifies a partition into contiguous intervals. -/
def MonotoneBlocks (κ : Nat → Nat) : Prop := ∀ {a b}, a ≤ b → κ a ≤ κ b

theorem site_before_of_block_before {κ : Nat → Nat} (h : MonotoneBlocks κ)
    {a b : Nat} (lt : κ a < κ b) : a < b := by
  by_cases ba : b ≤ a
  · have := h ba
    omega
  · omega

theorem same_block_between {κ : Nat → Nat} (h : MonotoneBlocks κ) {a b x : Nat}
    (ab : κ a = κ b) (hx : Between a b x) : κ x = κ a := by
  obtain ⟨ax, xb⟩ := hx
  have := h (Nat.le_of_lt ax)
  have := h (Nat.le_of_lt xb)
  omega

/-- Two distinct blocks can contact one another only in reversed site order. -/
theorem reversed_contacts (M : Folding) {κ : Nat → Nat} (h : MonotoneBlocks κ)
    {a b u v : Nat} (h₁ : κ a = κ b) (h₂ : κ u = κ v) (different : κ a ≠ κ u)
    (ab : a < b) (au : M.edge a u) (bv : M.edge b v) : v < u := by
  have vu : v ≠ u := by
    rintro rfl
    have := M.uniquePartner (M.symm au) (M.symm bv)
    omega
  by_cases left : κ a < κ u
  · have bu := site_before_of_block_before h (a := b) (b := u) (by omega)
    have n : ¬ u < v := fun uv => M.noAlternation ab bu uv au bv
    omega
  · have va := site_before_of_block_before h (a := v) (b := a) (by omega)
    have n : ¬ u < v := fun uv => M.noAlternation uv va ab (M.symm au) (M.symm bv)
    omega

/-- Within a block, no contact to a third block can interrupt contacts to a fixed partner. -/
theorem partner_group_convex (M : Folding) {κ : Nat → Nat} (h : MonotoneBlocks κ)
    {a b u v x y : Nat} (h₁ : κ a = κ b) (h₂ : κ u = κ v) (different : κ a ≠ κ u)
    (au : M.edge a u) (bv : M.edge b v) (xx : Between a b x) (xy : M.edge x y) :
    κ y = κ a ∨ κ y = κ u := by
  have ab : a < b := Nat.lt_trans xx.1 xx.2
  have vu := reversed_contacts M h h₁ h₂ different ab au bv
  by_cases left : κ a < κ u
  · have b_v := site_before_of_block_before h (a := b) (b := v) (by omega)
    rcases lens M ab b_v vu au bv (Or.inl xx) xy with y₁ | y₂
    · exact Or.inl (same_block_between h h₁ y₁)
    · exact Or.inr ((same_block_between h h₂.symm y₂).trans h₂.symm)
  · have u_a := site_before_of_block_before h (a := u) (b := a) (by omega)
    rcases lens M vu u_a ab (M.symm bv) (M.symm au) (Or.inr xx) xy with y₁ | y₂
    · exact Or.inr ((same_block_between h h₂.symm y₁).trans h₂.symm)
    · exact Or.inl (same_block_between h h₁ y₂)

/-- Gaps associated with different partner blocks have disjoint interiors on a common strand.
    This is stronger than required: neither pair of contacts needs to be consecutive. -/
theorem distinct_partner_gaps_disjoint (M : Folding) {κ : Nat → Nat} (h : MonotoneBlocks κ)
    {a b c d p q r s : Nat} (_ab : a < b) (cd : c < d)
    (h₁ : κ a = κ b) (h₂ : κ c = κ d) (same : κ a = κ c)
    (h₃ : κ p = κ q) (h₄ : κ r = κ s) (dp : κ a ≠ κ p)
    (dr : κ c ≠ κ r) (partners : κ p ≠ κ r)
    (ap : M.edge a p) (bq : M.edge b q) (cr : M.edge c r) (ds : M.edge d s) :
    b ≤ c ∨ d ≤ a := by
  have ne : a ≠ c := by
    rintro rfl
    have := M.uniquePartner ap cr
    exact partners (congrArg κ this)
  have nc : ¬ Between a b c := by
    intro hc
    rcases partner_group_convex M h h₁ h₃ dp ap bq hc cr with h' | h' <;> omega
  have na : ¬ Between c d a := by
    intro ha
    rcases partner_group_convex M h h₂ h₄ dr cr ds ha ap with h' | h' <;> omega
  unfold Between at nc na
  omega

/-- Strict interleaving of two chords written with their left endpoints first. -/
def Interleaves (a b c d : Nat) : Prop :=
  (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

def Separate (a b c d : Nat) : Prop := a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d

/-- Pairwise support and ordering rules after expanding counts to actual sites. -/
structure PairOrder (κ : Nat → Nat) (a b c d : Nat) : Prop where
  support : ¬ Interleaves (κ a) (κ b) (κ c) (κ d)
  reverse : κ a = κ c ∨ κ b = κ d → (a < c ↔ d < b)
  bridge : κ b = κ c → b < c
  bridge' : κ d = κ a → d < a

/-- The support, partner-group order and reverse pairing jointly characterize noncrossing. -/
theorem block_order_iff {κ : Nat → Nat} (h : MonotoneBlocks κ) {a b c d : Nat}
    (hab : κ a < κ b) (hcd : κ c < κ d) (sep : Separate a b c d) :
    (¬ Interleaves a b c d) ↔ PairOrder κ a b c d := by
  obtain ⟨ac, ad, bc, bd⟩ := sep
  constructor
  · intro nc
    constructor
    · rintro (⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂,h₃⟩)
      · exact nc (Or.inl ⟨site_before_of_block_before h h₁, site_before_of_block_before h h₂,
                         site_before_of_block_before h h₃⟩)
      · exact nc (Or.inr ⟨site_before_of_block_before h h₁, site_before_of_block_before h h₂,
                         site_before_of_block_before h h₃⟩)
    · intro common
      have cross₁ := site_before_of_block_before h (a := a) (b := d) (by rcases common with _ | _ <;> omega)
      have cross₂ := site_before_of_block_before h (a := c) (b := b) (by rcases common with _ | _ <;> omega)
      unfold Interleaves at nc
      omega
    · intro common
      have l := site_before_of_block_before h (a := a) (b := c) (by omega)
      have r := site_before_of_block_before h (a := b) (b := d) (by omega)
      unfold Interleaves at nc
      omega
    · intro common
      have l := site_before_of_block_before h (a := c) (b := a) (by omega)
      have r := site_before_of_block_before h (a := d) (b := b) (by omega)
      unfold Interleaves at nc
      omega
  · intro ord
    rintro (⟨l,m,r⟩ | ⟨l,m,r⟩)
    · have h₁ := h (Nat.le_of_lt l)
      have h₂ := h (Nat.le_of_lt m)
      have h₃ := h (Nat.le_of_lt r)
      by_cases eq₁ : κ a = κ c
      · have := (ord.reverse (Or.inl eq₁)).mp l
        omega
      by_cases eq₂ : κ c = κ b
      · have := ord.bridge eq₂.symm
        omega
      by_cases eq₃ : κ b = κ d
      · have := (ord.reverse (Or.inr eq₃)).mp l
        omega
      exact ord.support (Or.inl ⟨by omega, by omega, by omega⟩)
    · have h₁ := h (Nat.le_of_lt l)
      have h₂ := h (Nat.le_of_lt m)
      have h₃ := h (Nat.le_of_lt r)
      by_cases eq₁ : κ a = κ c
      · have := (ord.reverse (Or.inl eq₁)).mpr r
        omega
      by_cases eq₂ : κ d = κ a
      · have := ord.bridge' eq₂
        omega
      by_cases eq₃ : κ b = κ d
      · have := (ord.reverse (Or.inr eq₃)).mpr r
        omega
      exact ord.support (Or.inr ⟨by omega, by omega, by omega⟩)

/-- One edge slot per unit of a contact count. All order tests other than the last one
    use block identities for the partners. The last one reverses the site ranks
    inside one individual block pair. The type of slots may be any finite index type. -/
structure Layout {ι : Type} (κ : Nat → Nat) (lo hi : ι → Nat) : Prop where
  forward : ∀ e, κ (lo e) < κ (hi e)
  separate : ∀ e f, e ≠ f → Separate (lo e) (hi e) (lo f) (hi f)
  support : ∀ e f, ¬ Interleaves (κ (lo e)) (κ (hi e)) (κ (lo f)) (κ (hi f))
  rightGroups : ∀ e f, κ (lo e) = κ (lo f) → κ (hi e) < κ (hi f) → lo f < lo e
  leftGroups : ∀ e f, κ (hi e) = κ (hi f) → κ (lo e) < κ (lo f) → hi f < hi e
  precedingFirst : ∀ e f, κ (hi e) = κ (lo f) → hi e < lo f
  reverseRanks : ∀ e f, κ (lo e) = κ (lo f) → κ (hi e) = κ (hi f) →
                         (lo e < lo f ↔ hi f < hi e)

theorem layout_pair_order {ι : Type} {κ : Nat → Nat} {lo hi : ι → Nat}
    (h : MonotoneBlocks κ) (lay : Layout κ lo hi) (e f : ι) :
    PairOrder κ (lo e) (hi e) (lo f) (hi f) := by
  refine ⟨lay.support e f, ?_, lay.precedingFirst e f, lay.precedingFirst f e⟩
  intro common
  rcases common with left | right
  · by_cases right : κ (hi e) = κ (hi f)
    · exact lay.reverseRanks e f left right
    by_cases lt : κ (hi e) < κ (hi f)
    · have := lay.rightGroups e f left lt
      have := site_before_of_block_before h lt
      omega
    · have lt' : κ (hi f) < κ (hi e) := by omega
      have := lay.rightGroups f e left.symm lt'
      have := site_before_of_block_before h lt'
      omega
  · by_cases left : κ (lo e) = κ (lo f)
    · exact lay.reverseRanks e f left right
    by_cases lt : κ (lo e) < κ (lo f)
    · have := lay.leftGroups e f right lt
      have := site_before_of_block_before h lt
      omega
    · have lt' : κ (lo f) < κ (lo e) := by omega
      have := lay.leftGroups f e right.symm lt'
      have := site_before_of_block_before h lt'
      omega

def Drawn {ι : Type} (lo hi : ι → Nat) (a b : Nat) : Prop :=
  ∃ e, (lo e = a ∧ hi e = b) ∨ (lo e = b ∧ hi e = a)

private theorem drawn_forward {ι : Type} {lo hi : ι → Nat} (forward : ∀ e, lo e < hi e)
    {a b : Nat} (ab : a < b) (edge : Drawn lo hi a b) : ∃ e, lo e = a ∧ hi e = b := by
  obtain ⟨e, direct | back⟩ := edge
  · exact ⟨e, direct⟩
  · obtain ⟨_,_⟩ := back
    have := forward e
    omega

/-- Placing ordered groups and joining equal block-pair lists in reverse order
    really yields a matching on the backbone, with exactly the given site pairs. -/
theorem realize_layout {ι : Type} {κ : Nat → Nat} {lo hi : ι → Nat}
    (h : MonotoneBlocks κ) (lay : Layout κ lo hi) :
    ∃ M : Folding, ∀ x y, M.edge x y ↔ Drawn lo hi x y := by
  have forward : ∀ e, lo e < hi e := fun e => site_before_of_block_before h (lay.forward e)
  refine ⟨⟨Drawn lo hi, ?_, ?_, ?_, ?_⟩, fun _ _ => Iff.rfl⟩
  · rintro a b ⟨e, h' | h'⟩
    · exact ⟨e, Or.inr h'⟩
    · exact ⟨e, Or.inl h'⟩
  · rintro a ⟨e, ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩⟩ <;> have := forward e <;> omega
  · rintro a b c ⟨e, he⟩ ⟨f, hf⟩
    by_cases ef : e = f
    · subst f
      have := forward e
      rcases he with ⟨_,_⟩ | ⟨_,_⟩ <;> rcases hf with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
    · obtain ⟨_,_,_,_⟩ := lay.separate e f ef
      rcases he with ⟨_,_⟩ | ⟨_,_⟩ <;> rcases hf with ⟨_,_⟩ | ⟨_,_⟩ <;> omega
  · intro a b c d ab bc cd ac bd
    obtain ⟨e,el,er⟩ := drawn_forward forward (Nat.lt_trans ab bc) ac
    obtain ⟨f,fl,fr⟩ := drawn_forward forward (Nat.lt_trans bc cd) bd
    have ef : e ≠ f := by rintro rfl; omega
    have nc := (block_order_iff h (lay.forward e) (lay.forward f) (lay.separate e f ef)).mpr
                 (layout_pair_order h lay e f)
    exact nc (Or.inl ⟨by omega, by omega, by omega⟩)

end RNA.Geometry

namespace RNA.Geometry

/-- The alternating arm word starts with U (true); false stands for its filler letter. -/
def letterAt (i : Nat) : Bool := decide (i % 2 = 0)

theorem letterAt_succ (i : Nat) : letterAt (i + 1) = !letterAt i := by
  have h : (i + 1) % 2 = if i % 2 = 0 then 1 else 0 := by split <;> omega
  by_cases even : i % 2 = 0 <;> simp [letterAt, h, even]

/-- Fits describes placements at actual distinct sites in the half-open interval [start,limit). -/
def Fits : Nat → Nat → List Bool → Prop
  | start, limit, [] => start ≤ limit
  | start, limit, x :: xs => ∃ i, start ≤ i ∧ i < limit ∧ letterAt i = x ∧ Fits (i+1) limit xs

def span : Bool → List Bool → Nat
  | _, [] => 0
  | next, x :: xs => (if next = x then 1 else 2) + span (!x) xs

/-- Each switch saves one site; so does a first request for the site's actual letter. -/
def savings : Bool → List Bool → Nat
  | _, [] => 0
  | next, x :: xs => (if next = x then 1 else 0) + savings (!x) xs

private theorem not_eq_other {a b : Bool} (diff : a ≠ b) : (!a) = b := by
  cases a <;> cases b <;> simp_all

/-- Greedy placement has the smallest possible ending position. -/
theorem fits_iff_span (start limit : Nat) (xs : List Bool) :
    Fits start limit xs ↔ start + span (letterAt start) xs ≤ limit := by
  induction xs generalizing start limit with
  | nil => simp [Fits, span]
  | cons x xs ih =>
    let j := if letterAt start = x then start else start + 1
    have sj : start ≤ j := by dsimp [j]; split <;> omega
    have val : letterAt j = x := by
      dsimp [j]
      split
      · assumption
      · rename_i diff
        exact (letterAt_succ start).trans (not_eq_other diff)
    have pos : j + 1 = start + (if letterAt start = x then 1 else 2) := by
      dsimp [j]
      split <;> omega
    change (∃ i, start ≤ i ∧ i < limit ∧ letterAt i = x ∧ Fits (i + 1) limit xs) ↔ _
    simp only [span]
    constructor
    · rintro ⟨i, si, _, xi, fit⟩
      have ji : j ≤ i := by
        dsimp [j]
        split
        · exact si
        · rename_i diff
          have ne : start ≠ i := fun eq => diff ((congrArg letterAt eq).trans xi)
          omega
      have tail := (ih (i + 1) limit).mp fit
      rw [letterAt_succ, xi] at tail
      omega
    · intro sufficient
      refine ⟨j, sj, by omega, val, (ih (j + 1) limit).mpr ?_⟩
      rw [letterAt_succ, val]
      omega

theorem span_add_savings (next : Bool) (xs : List Bool) :
    span next xs + savings next xs = 2 * xs.length := by
  induction xs generalizing next with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (!x)
    by_cases same : next = x <;> simp [span, savings, same] <;> omega

/-- The manuscript's signed capacity test includes empty requests and arbitrary positive arms. -/
theorem alternating_arm_capacity {h : Nat} (positive : 0 < h) (xs : List Bool) (δ : Int)
    (occupied : (xs.length : Int) = (h : Int) + δ) :
    Fits 0 (2*h-1) xs ↔ 2*δ ≤ (savings true xs : Int) - 1 := by
  rw [fits_iff_span]
  have zero : letterAt 0 = true := rfl
  rw [zero, Nat.zero_add]
  have eq := span_add_savings true xs
  omega

/-- A group encodes one requested letter and its multiplicity minus one. -/
def expandGroups : List (Bool × Nat) → List Bool
  | [] => []
  | (x, n) :: gs => List.replicate (n+1) x ++ expandGroups gs

private theorem extra_copies_save_nothing (x : Bool) (n : Nat) (xs : List Bool) :
    savings (!x) (List.replicate n x ++ xs) = savings (!x) xs := by
  have ne : (!x) ≠ x := by cases x <;> decide
  induction n with
  | zero => rfl
  | succ n ih => simpa [List.replicate_succ, savings, ne] using ih

/-- Fixed positive groups preserve savings even when the new counts inside them differ. -/
theorem savings_of_groups (next : Bool) (groups : List (Bool × Nat)) :
    savings next (expandGroups groups) = savings next (groups.map Prod.fst) := by
  induction groups generalizing next with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨x,n⟩ := g
    simp [expandGroups, List.replicate_succ, savings, extra_copies_save_nothing, ih]

end RNA.Geometry

namespace RNA.Geometry

/-- Both positions of the new leaf are excluded from the retained backbone. -/
def OutsideLeaf (k x : Nat) : Prop := x ≠ k ∧ x ≠ k + 1

/-- The unordered pair {a,b} is {u,v}. -/
def Ends (u v a b : Nat) : Prop := (a = u ∧ b = v) ∨ (a = v ∧ b = u)

private theorem ends_symm {u v a b : Nat} (xy : Ends u v a b) : Ends u v b a := by
  unfold Ends at *
  omega

private theorem ends_unique {u v x y z : Nat} (xy : Ends u v x y) (xz : Ends u v x z) : y = z := by
  unfold Ends at *
  omega

def Retained (M : Folding) (k a b : Nat) : Prop := M.edge a b ∧ OutsideLeaf k a ∧ OutsideLeaf k b

/-- Two former external partners become a complementary chord. -/
def Rewired (M : Folding) (k a b : Nat) : Prop :=
  ∃ u v, OutsideLeaf k u ∧ OutsideLeaf k v ∧ M.edge k u ∧ M.edge (k+1) v ∧ Ends u v a b

def SmoothEdge (M : Folding) (k a b : Nat) : Prop :=
  Retained M k a b ∨ Ends k (k+1) a b ∨ Rewired M k a b

private theorem rewired_at {M : Folding} {k a b : Nat} (rew : Rewired M k a b) :
    OutsideLeaf k a ∧ OutsideLeaf k b ∧ (M.edge a k ∨ M.edge a (k+1)) := by
  obtain ⟨u,v,ou,ov,uk,vk,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := rew
  · exact ⟨ou, ov, Or.inl (M.symm uk)⟩
  · exact ⟨ov, ou, Or.inr (M.symm vk)⟩

private theorem rewired_same {M : Folding} {k a b c d : Nat}
    (one : Rewired M k a b) (two : Rewired M k c d) : Ends a b c d := by
  obtain ⟨u,v,_,_,ku,kv,first⟩ := one
  obtain ⟨u',v',_,_,ku',kv',second⟩ := two
  have := M.uniquePartner ku ku'
  have := M.uniquePartner kv kv'
  unfold Ends at *
  omega

private theorem retained_vs_rewired {M : Folding} {k a b c : Nat}
    (ret : Retained M k a b) (rew : Rewired M k a c) : False := by
  obtain ⟨ab, _, b₀, b₁⟩ := ret
  rcases (rewired_at rew).2.2 with ak | ak
  · exact b₀ (M.uniquePartner ab ak)
  · exact b₁ (M.uniquePartner ab ak)

private theorem retained_vs_leaf {M : Folding} {k a b c : Nat}
    (ret : Retained M k a b) (leaf : Ends k (k+1) a c) : False := by
  obtain ⟨_, ⟨h₀,h₁⟩, _⟩ := ret
  unfold Ends at leaf
  omega

private theorem rewired_vs_leaf {M : Folding} {k a b c : Nat}
    (rew : Rewired M k a b) (leaf : Ends k (k+1) a c) : False := by
  obtain ⟨⟨h₀,h₁⟩, _, _⟩ := rewired_at rew
  unfold Ends at leaf
  omega

private theorem smooth_unique {M : Folding} {k a b c : Nat}
    (ab : SmoothEdge M k a b) (ac : SmoothEdge M k a c) : b = c := by
  rcases ab with ret | leaf | rew <;> rcases ac with ret' | leaf' | rew'
  · exact M.uniquePartner ret.1 ret'.1
  · exact (retained_vs_leaf ret leaf').elim
  · exact (retained_vs_rewired ret rew').elim
  · exact (retained_vs_leaf ret' leaf).elim
  · exact ends_unique leaf leaf'
  · exact (rewired_vs_leaf rew' leaf).elim
  · exact (retained_vs_rewired ret' rew).elim
  · exact (rewired_vs_leaf rew leaf').elim
  · have same := rewired_same rew rew'
    unfold Ends at same
    omega

private theorem edge_same_side (M : Folding) {l r a b : Nat} (lr : M.edge l r) (ab : M.edge a b) :
    Between l r a ↔ Between l r b :=
  ⟨fun ha => inside_closed M lr ab ha, fun hb => inside_closed M lr (M.symm ab) hb⟩

/-- The smooth replacement preserves which side of every retained chord each partner occupies. -/
theorem smooth_same_side {M : Folding} {k l r a b : Nat}
    (ret : Retained M k l r) (ab : SmoothEdge M k a b) : Between l r a ↔ Between l r b := by
  obtain ⟨lr, ⟨l₀,l₁⟩, ⟨r₀,r₁⟩⟩ := ret
  have adj : Between l r k ↔ Between l r (k+1) := by unfold Between; omega
  rcases ab with original | leaf | rew
  · exact edge_same_side M lr original.1
  · rcases leaf with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact adj
    · exact adj.symm
  · obtain ⟨u,v,_,_,ku,kv,orient⟩ := rew
    have uv := ((edge_same_side M lr ku).symm.trans adj).trans (edge_same_side M lr kv)
    rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact uv
    · exact uv.symm

private theorem smooth_noncrossing {M : Folding} {k a b c d : Nat} (ab : a < b) (bc : b < c)
    (cd : c < d) (ac : SmoothEdge M k a c) (bd : SmoothEdge M k b d) : False := by
  rcases ac with ret | leaf | rew
  · have side := smooth_same_side ret bd
    unfold Between at side
    omega
  · unfold Ends at leaf
    omega
  · rcases bd with ret' | leaf' | rew'
    · have side := smooth_same_side ret' (Or.inr (Or.inr rew))
      unfold Between at side
      omega
    · unfold Ends at leaf'
      omega
    · have same := rewired_same rew rew'
      unfold Ends at same
      omega

/-- Normalize any backbone matching at adjacent sites, retaining every disjoint old edge,
    adding the leaf, and reconnecting its two external partners exactly when both exist. -/
def normalizeLeaf (M : Folding) (k : Nat) : Folding where
  edge := SmoothEdge M k
  symm := by
    rintro a b (ret | leaf | rew)
    · exact Or.inl ⟨M.symm ret.1, ret.2.2, ret.2.1⟩
    · exact Or.inr (Or.inl (ends_symm leaf))
    · obtain ⟨u,v,hu,hv,ku,kv,ends⟩ := rew
      exact Or.inr (Or.inr ⟨u,v,hu,hv,ku,kv,ends_symm ends⟩)
  irreflexive := by
    rintro a (ret | leaf | rew)
    · exact M.irreflexive ret.1
    · unfold Ends at leaf
      omega
    · obtain ⟨u,v,_,_,ku,kv,ends⟩ := rew
      have uv : u = v := by unfold Ends at ends; omega
      subst v
      have := M.uniquePartner (M.symm ku) (M.symm kv)
      omega
  uniquePartner := smooth_unique
  noAlternation := smooth_noncrossing

/-- This checks the nucleotide compatibility of the normalized matching for any
    involutive complement, including the Watson–Crick complement. -/
theorem normalizeLeaf_compatible {α : Type} (comp : α → α) (inv : ∀ z, comp (comp z) = z)
    (word : Nat → α) (M : Folding) (k : Nat) (leaf : word (k+1) = comp (word k))
    (compatible : ∀ {a b}, M.edge a b → word b = comp (word a)) :
    ∀ {a b}, (normalizeLeaf M k).edge a b → word b = comp (word a) := by
  rintro a b (ret | new | rew)
  · exact compatible ret.1
  · rcases new with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact leaf
    · rw [leaf, inv]
  · obtain ⟨u,v,_,_,ku,kv,ends⟩ := rew
    have hu := compatible ku
    have hv := compatible kv
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rw [hu, hv, leaf]
    · rw [hu, hv, leaf, inv]

end RNA.Geometry

namespace RNA.Geometry

/-- Remove the normalized adjacent pair, leaving the original sites in place. -/
def OldPart (M : Folding) (k l r : Nat) : Prop := Retained M k l r ∨ Rewired M k l r

theorem oldPart_eq {M : Folding} {k a b : Nat} (oa : OutsideLeaf k a) (_ob : OutsideLeaf k b) :
    OldPart M k a b ↔ (normalizeLeaf M k).edge a b := by
  constructor
  · rintro (ret | rew)
    · exact Or.inl ret
    · exact Or.inr (Or.inr rew)
  · rintro (ret | leaf | rew)
    · exact Or.inl ret
    · obtain ⟨a₀,a₁⟩ := oa
      unfold Ends at leaf
      omega
    · exact Or.inr rew

def ExternalAt (M : Folding) (k a : Nat) : Prop := M.edge k a ∨ M.edge (k+1) a

/-- Visibility of a site from the gap: no edge disjoint from the site separates them. -/
def Visible (T : Nat → Nat → Prop) (k a : Nat) : Prop :=
  ∀ {l r}, l < r → T l r → l ≠ a → r ≠ a → (Between l r k ↔ Between l r a)

theorem former_partner_visible {M : Folding} {k a : Nat} (external : ExternalAt M k a) :
    Visible (OldPart M k) k a := by
  rintro l r _ (ret | rew) nl nr
  · obtain ⟨lr, ⟨l₀,l₁⟩, ⟨r₀,r₁⟩⟩ := ret
    rcases external with x | x
    · exact edge_same_side M lr x
    · have adj : Between l r k ↔ Between l r (k+1) := by unfold Between; omega
      exact adj.trans (edge_same_side M lr x)
  · obtain ⟨u,v,_,_,ku,kv,ends⟩ := rew
    unfold Ends at ends
    rcases external with x | x
    · have := M.uniquePartner x ku
      omega
    · have := M.uniquePartner x kv
      omega

/-- Starting immediately after the leaf and traversing the circle forwards, v occurs before u. -/
def CyclicBefore (k v u : Nat) : Prop :=
  (k + 1 < v ∧ v < u) ∨ (v < u ∧ u < k) ∨ (u < k ∧ k + 1 < v)

theorem former_partners_ordered {M : Folding} {k u v : Nat}
    (ou : OutsideLeaf k u) (ov : OutsideLeaf k v) (ku : M.edge k u) (kv : M.edge (k+1) v) :
    CyclicBefore k v u := by
  obtain ⟨u₀,u₁⟩ := ou
  obtain ⟨v₀,v₁⟩ := ov
  have uv : u ≠ v := by
    rintro rfl
    have := M.uniquePartner (M.symm ku) (M.symm kv)
    omega
  have ord : k < k+1 := by omega
  have n₁ : ¬ (u < v ∧ v < k) := fun h => M.noAlternation h.1 h.2 ord (M.symm ku) (M.symm kv)
  have n₂ : ¬ (k+1 < u ∧ u < v) := fun h => M.noAlternation ord h.1 h.2 ku kv
  have n₃ : ¬ (v < k ∧ k+1 < u) := fun h => M.noAlternation h.1 ord h.2 (M.symm kv) ku
  unfold CyclicBefore
  omega

def FreeIn (T : Nat → Nat → Prop) (x : Nat) : Prop := ∀ y, ¬ T x y

private theorem external_left_free {M : Folding} {k a : Nat} (ku : M.edge k a)
    (right : FreeIn M.edge (k+1)) : FreeIn (OldPart M k) a := by
  rintro b (ret | rew)
  · have := M.uniquePartner (M.symm ku) ret.1
    exact ret.2.2.1 this.symm
  · obtain ⟨_,v,_,_,_,kv,_⟩ := rew
    exact right v kv

private theorem external_right_free {M : Folding} {k a : Nat} (kv : M.edge (k+1) a)
    (left : FreeIn M.edge k) : FreeIn (OldPart M k) a := by
  rintro b (ret | rew)
  · have := M.uniquePartner (M.symm kv) ret.1
    exact ret.2.2.2 this.symm
  · obtain ⟨u,_,_,_,ku,_,_⟩ := rew
    exact left u ku

/-- If the normalized old matching is the designed target, its attachment-face conditions
    rule out every nontrivial reversal of the normalization. The nonempty premise holds at
    a maximum because a pair of free adjacent complementary sites can be added. -/
theorem normalized_target_forces_leaf {α : Type} (comp : α → α) (inv : ∀ z, comp (comp z) = z)
    (word : Nat → α) (M : Folding) (k : Nat) (complementary : word (k+1) = comp (word k))
    (compatible : ∀ {a b}, M.edge a b → word b = comp (word a))
    (nonempty : ¬ (FreeIn M.edge k ∧ FreeIn M.edge (k+1)))
    (dotGuard : ∀ x, OutsideLeaf k x → Visible (OldPart M k) k x → FreeIn (OldPart M k) x →
                  word x ≠ word k ∧ word x ≠ word (k+1))
    (edgeGuard : ∀ u v, OldPart M k v u → Visible (OldPart M k) k u →
                   Visible (OldPart M k) k v → CyclicBefore k v u → word v ≠ word k) :
    M.edge k (k+1) := by
  by_cases paired : M.edge k (k+1)
  · exact paired
  have outL : ∀ {u}, M.edge k u → OutsideLeaf k u := by
    intro u ku
    exact ⟨fun h => M.irreflexive (h ▸ ku), fun h => paired (h ▸ ku)⟩
  have outR : ∀ {v}, M.edge (k+1) v → OutsideLeaf k v := by
    intro v kv
    exact ⟨fun h => paired (M.symm (h ▸ kv)), fun h => M.irreflexive (h ▸ kv)⟩
  by_cases left : ∃ u, M.edge k u
  · obtain ⟨u,ku⟩ := left
    have seenU : Visible (OldPart M k) k u := former_partner_visible (Or.inl ku : ExternalAt M k u)
    by_cases right : ∃ v, M.edge (k+1) v
    · obtain ⟨v,kv⟩ := right
      have seenV : Visible (OldPart M k) k v := former_partner_visible (Or.inr kv : ExternalAt M k v)
      have old : OldPart M k v u := Or.inr ⟨u,v,outL ku,outR kv,ku,kv,Or.inr ⟨rfl,rfl⟩⟩
      have guard := edgeGuard u v old seenU seenV (former_partners_ordered (outL ku) (outR kv) ku kv)
      apply False.elim
      exact guard ((compatible kv).trans (by rw [complementary, inv]))
    · have freeR : FreeIn M.edge (k+1) := fun y h => right ⟨y,h⟩
      have guard := (dotGuard u (outL ku) seenU (external_left_free ku freeR)).2
      exact (guard ((compatible ku).trans complementary.symm)).elim
  · have freeL : FreeIn M.edge k := fun y h => left ⟨y,h⟩
    by_cases right : ∃ v, M.edge (k+1) v
    · obtain ⟨v,kv⟩ := right
      have seenV : Visible (OldPart M k) k v := former_partner_visible (Or.inr kv : ExternalAt M k v)
      have guard := (dotGuard v (outR kv) seenV (external_right_free kv freeL)).1
      exact (guard ((compatible kv).trans (by rw [complementary, inv]))).elim
    · exact (nonempty ⟨freeL, fun y h => right ⟨y,h⟩⟩).elim

end RNA.Geometry

#print axioms RNA.Geometry.lens
#print axioms RNA.Geometry.distinct_partner_gaps_disjoint
#print axioms RNA.Geometry.block_order_iff
#print axioms RNA.Geometry.realize_layout
#print axioms RNA.Geometry.alternating_arm_capacity
#print axioms RNA.Geometry.savings_of_groups
#print axioms RNA.Geometry.normalizeLeaf_compatible
#print axioms RNA.Geometry.normalized_target_forces_leaf
