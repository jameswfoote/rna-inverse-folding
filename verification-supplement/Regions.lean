import IsolationSaturation

/-! A fixed compatible chord decomposes a finite noncrossing matching into
its interior and its exterior, including chords spanning the whole interior.
The exterior retains the backbone order of all its surviving sites. -/
namespace WCRegions
open WCSaturation

def Legal (wc : ℕ → ℕ → Prop) (sites : Finset ℕ) (S : Finset Arc) : Prop :=
  Valid wc S ∧ ∀ e ∈ S, e.1 ∈ sites ∧ e.2 ∈ sites

def Maximum (P : Finset Arc → Prop) (T : Finset Arc) : Prop :=
  P T ∧ ∀ R, P R → R.card ≤ T.card

def Unique (P : Finset Arc → Prop) (T : Finset Arc) : Prop :=
  P T ∧ ∀ R, P R → T.card ≤ R.card → R = T

theorem unique_max {P : Finset Arc → Prop} {T : Finset Arc} (u : Unique P T) : Maximum P T := by
  refine ⟨u.1,?_⟩
  intro R h
  by_cases le : T.card ≤ R.card
  · rw [u.2 R h le]
  · omega

theorem maximum_exists (wc : ℕ → ℕ → Prop) (sites : Finset ℕ) :
    ∃ M, Maximum (Legal wc sites) M := by
  classical
  let options := (sites ×ˢ sites).powerset.filter (Legal wc sites)
  have iff_legal (R : Finset Arc) : R ∈ options ↔ Legal wc sites R := by
    constructor
    · exact fun h => (Finset.mem_filter.mp h).2
    · intro h
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun e he =>
        Finset.mem_product.mpr (h.2 e he)),h⟩
  have nonempty : options.Nonempty := by
    refine ⟨∅,(iff_legal _).mpr ⟨⟨by simp,by simp⟩,by simp⟩⟩
  obtain ⟨M,hm,best⟩ := Finset.exists_max_image options Finset.card nonempty
  exact ⟨M,(iff_legal _).mp hm,fun R h => best R ((iff_legal _).mpr h)⟩

def interior (D : Finset ℕ) (c : Arc) := D.filter (fun x => c.1 < x ∧ x < c.2)
def exterior (D : Finset ℕ) (c : Arc) := D.filter (fun x => x < c.1 ∨ c.2 < x)
def restrict (D : Finset ℕ) (M : Finset Arc) := M.filter (fun e => e.1∈D ∧ e.2∈D)
def join (c : Arc) (I O : Finset Arc) := insert c (I ∪ O)

theorem restricted {wc : ℕ → ℕ → Prop} {D : Finset ℕ} {M : Finset Arc}
    (legal : Legal wc D M) (E : Finset ℕ) : Legal wc E (restrict E M) := by
  refine ⟨⟨fun e h => legal.1.1 _ (Finset.mem_filter.mp h).1, ?_⟩,?_⟩
  · intro e he f hf neq
    exact legal.1.2 _ (Finset.mem_filter.mp he).1 _ (Finset.mem_filter.mp hf).1 neq
  · intro e he
    exact (Finset.mem_filter.mp he).2

theorem sides {D : Finset ℕ} {c e : Arc} (ord : c.1 < c.2) (eo : e.1 < e.2)
    (fit : Fits c e) (bounds : e.1∈D ∧ e.2∈D) :
    (e.1∈interior D c ∧ e.2∈interior D c) ∨ (e.1∈exterior D c ∧ e.2∈exterior D c) := by
  simp only [interior,exterior,Finset.mem_filter,bounds.1,bounds.2,true_and]
  unfold Fits at fit
  omega

theorem split_exact {wc : ℕ → ℕ → Prop} {D : Finset ℕ} {S : Finset Arc} {c : Arc}
    (good : Legal wc D S) (fixed : c ∈ S) :
    join c (restrict (interior D c) S) (restrict (exterior D c) S) = S := by
  ext e
  constructor
  · intro h
    rcases Finset.mem_insert.mp h with rfl|h
    · exact fixed
    · rcases Finset.mem_union.mp h with h|h <;> exact (Finset.mem_filter.mp h).1
  · intro he
    apply Finset.mem_insert.mpr
    by_cases eq : e = c
    · exact Or.inl eq
    · have fit := good.1.2 _ fixed _ he (Ne.symm eq)
      have choice := sides (good.1.1 _ fixed).1 (good.1.1 _ he).1 fit (good.2 e he)
      apply Or.inr
      apply Finset.mem_union.mpr
      exact choice.imp (fun h => Finset.mem_filter.mpr ⟨he,h⟩)
        (fun h => Finset.mem_filter.mpr ⟨he,h⟩)

theorem adjacent_regions {D : Finset ℕ} {c e f : Arc}
    (p : e.1∈interior D c ∧ e.2∈interior D c)
    (q : f.1∈exterior D c ∧ f.2∈exterior D c) :
    Fits e f := by
  simp only [interior,exterior,Finset.mem_filter] at p q
  unfold Fits
  omega

/-- Any two valid regional matchings join to a valid global matching; the
score is additive and both projections recover the original matchings. -/
theorem joined {wc : ℕ → ℕ → Prop} {D : Finset ℕ} {I O : Finset Arc} {c : Arc}
    (ordered : c.1 < c.2) (wcC : wc c.1 c.2) (bc : c.1 ∈ D ∧ c.2 ∈ D)
    (iGood : Legal wc (interior D c) I) (oGood : Legal wc (exterior D c) O) :
    Legal wc D (join c I O) ∧ (join c I O).card = I.card+O.card+1 ∧
    restrict (interior D c) (join c I O) = I ∧ restrict (exterior D c) (join c I O) = O := by
  have disjoint {x : ℕ} (p : x ∈ interior D c) (q : x ∈ exterior D c) : False := by
    have p' := (Finset.mem_filter.mp p).2
    have q' := (Finset.mem_filter.mp q).2
    omega
  have ci : c.1 ∉ interior D c := by simp [interior]
  have co : c.1 ∉ exterior D c := by simp [exterior,not_lt_of_ge ordered.le]
  have ciFit (e : Arc) (he : e ∈ I) : Fits c e := by
    obtain ⟨u,v⟩ := iGood.2 e he
    have x := (Finset.mem_filter.mp u).2
    have y := (Finset.mem_filter.mp v).2
    unfold Fits
    omega
  have coFit (e : Arc) (he : e ∈ O) : Fits c e := by
    obtain ⟨u,v⟩ := oGood.2 e he
    have x := (Finset.mem_filter.mp u).2
    have y := (Finset.mem_filter.mp v).2
    unfold Fits
    omega
  have mixed (e : Arc) (he : e ∈ I) (f : Arc) (hf : f ∈ O) : Fits e f :=
    adjacent_regions (iGood.2 _ he) (oGood.2 _ hf)
  have separate : Disjoint I O := by
    refine Finset.disjoint_left.mpr ?_
    intro e he hf
    exact disjoint (iGood.2 _ he).1 (oGood.2 _ hf).1
  have alone : c ∉ I ∪ O := by
    intro hc
    rcases Finset.mem_union.mp hc with h|h
    · exact ci (iGood.2 _ h).1
    · exact co (oGood.2 _ h).1
  have classes (e : Arc) : e∈join c I O ↔ e=c ∨ e∈I ∨ e∈O := by simp [join]
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_,?_,?_⟩
  · intro e he
    rcases (classes _).mp he with rfl|h|h
    · exact ⟨ordered,wcC⟩
    · exact iGood.1.1 _ h
    · exact oGood.1.1 _ h
  · intro e he f hf neq
    rcases (classes _).mp he with rfl|h|h <;> rcases (classes _).mp hf with rfl|k|k
    · exact (neq rfl).elim
    · exact ciFit _ k
    · exact coFit _ k
    · exact fits_symm (ciFit _ h)
    · exact iGood.1.2 _ h _ k neq
    · exact mixed _ h _ k
    · exact fits_symm (coFit _ h)
    · exact fits_symm (mixed _ k _ h)
    · exact oGood.1.2 _ h _ k neq
  · intro e he
    rcases (classes _).mp he with rfl|h|h
    · exact bc
    · exact ⟨(Finset.mem_filter.mp (iGood.2 _ h).1).1,(Finset.mem_filter.mp (iGood.2 _ h).2).1⟩
    · exact ⟨(Finset.mem_filter.mp (oGood.2 _ h).1).1,(Finset.mem_filter.mp (oGood.2 _ h).2).1⟩
  · unfold join
    rw [Finset.card_insert_of_notMem alone,Finset.card_union_of_disjoint separate]
  · ext e
    constructor
    · intro h
      obtain ⟨ej,b⟩ := Finset.mem_filter.mp h
      rcases (classes _).mp ej with rfl|h|h
      · exact (ci b.1).elim
      · exact h
      · exact (disjoint b.1 (oGood.2 _ h).1).elim
    · intro h
      exact Finset.mem_filter.mpr ⟨(classes _).mpr (Or.inr (Or.inl h)),iGood.2 _ h⟩
  · ext e
    constructor
    · intro h
      obtain ⟨ej,b⟩ := Finset.mem_filter.mp h
      rcases (classes _).mp ej with rfl|h|h
      · exact (co b.1).elim
      · exact (disjoint (iGood.2 _ h).1 b.1).elim
      · exact h
    · intro h
      exact Finset.mem_filter.mpr ⟨(classes _).mpr (Or.inr (Or.inr h)),oGood.2 _ h⟩

/-- Unique optimality in the global problem is equivalent to unique optimality
in each region if every global maximum contains the chosen target chord. -/
theorem regional_iff {wc : ℕ → ℕ → Prop} {D : Finset ℕ} {T : Finset Arc} {c : Arc}
    (good : Legal wc D T) (fixed : c ∈ T)
    (forced : ∀ M, Maximum (Legal wc D) M → c ∈ M) :
    Unique (Legal wc D) T ↔
      Unique (Legal wc (interior D c)) (restrict (interior D c) T) ∧
      Unique (Legal wc (exterior D c)) (restrict (exterior D c) T) := by
  let di := interior D c
  let do' := exterior D c
  let I := restrict di T
  let O := restrict do' T
  have fi : Legal wc di I := restricted good _
  have fo : Legal wc do' O := restricted good _
  have cx := good.1.1 _ fixed
  have loc := good.2 _ fixed
  have recon : join c I O = T := split_exact good fixed
  have count : T.card = I.card + O.card + 1 := by
    have h := (joined cx.1 cx.2 loc fi fo).2.1
    rwa [recon] at h
  constructor
  · intro u
    constructor
    · refine ⟨fi,?_⟩
      intro R hr enough
      change I.card ≤ R.card at enough
      obtain ⟨hg,hs,projection,_⟩ := joined cx.1 cx.2 loc hr fo
      have eq := u.2 _ hg (by omega)
      rw [eq] at projection
      exact projection.symm
    · refine ⟨fo,?_⟩
      intro R hr enough
      change O.card ≤ R.card at enough
      obtain ⟨hg,hs,_,projection⟩ := joined cx.1 cx.2 loc fi hr
      have eq := u.2 _ hg (by omega)
      rw [eq] at projection
      exact projection.symm
  · rintro ⟨ui,uo⟩
    have maxi := unique_max ui
    have maxo := unique_max uo
    have allMax (M : Finset Arc) (best : Maximum (Legal wc D) M) : M = T := by
      have hit := forced _ best
      let mi := restrict di M
      let mo := restrict do' M
      have ri : Legal wc di mi := restricted best.1 _
      have ro : Legal wc do' mo := restricted best.1 _
      have rm : join c mi mo = M := split_exact best.1 hit
      have sum := (joined cx.1 cx.2 loc ri ro).2.1
      rw [rm] at sum
      have high := best.2 _ good
      have bi : mi.card ≤ I.card := maxi.2 _ ri
      have bo : mo.card ≤ O.card := maxo.2 _ ro
      have ei : mi = I := ui.2 _ ri (by change I.card ≤ mi.card; omega)
      have eo : mo = O := uo.2 _ ro (by change O.card ≤ mo.card; omega)
      rw [←rm,ei,eo,recon]
    obtain ⟨M,best⟩ := maximum_exists wc D
    have personal : Maximum (Legal wc D) T := allMax _ best ▸ best
    refine ⟨good,?_⟩
    intro R hr enough
    exact allMax R ⟨hr, fun Q hq => (personal.2 Q hq).trans enough⟩


/-- Regional optima can be chosen independently and retain global optimality
when any global maximum contains the cut. -/
theorem join_maxima {wc : ℕ → ℕ → Prop} {D : Finset ℕ} {c : Arc} {I O : Finset Arc}
    (fixed : ∀ M, Maximum (Legal wc D) M → c∈M)
    (mi : Maximum (Legal wc (interior D c)) I) (mo : Maximum (Legal wc (exterior D c)) O) :
    Maximum (Legal wc D) (join c I O) := by
  obtain ⟨M,m⟩ := maximum_exists wc D
  have hc := fixed M m
  have cx := m.1.1.1 _ hc
  have cb := m.1.2 _ hc
  have joinReady := joined cx.1 cx.2 cb mi.1 mo.1
  refine ⟨joinReady.1,?_⟩
  let A := restrict (interior D c) M
  let B := restrict (exterior D c) M
  have ai : Legal wc (interior D c) A := restricted m.1 _
  have bo : Legal wc (exterior D c) B := restricted m.1 _
  have split : join c A B = M := split_exact m.1 hc
  have total := (joined cx.1 cx.2 cb ai bo).2.1
  rw [split] at total
  have ua := mi.2 _ ai
  have ub := mo.2 _ bo
  have combined := joinReady.2.1
  intro R hr
  have high := m.2 _ hr
  omega

/-- Nested cuts are listed from the outside inward. Membership in each new
target enforces disjoint endpoints and containment in the previous cut. -/
def Nested (D : Finset ℕ) (T : Finset Arc) : List Arc → Prop
  | [] => True
  | c :: rest => c ∈ T ∧ Nested (interior D c) (restrict (interior D c) T) rest

theorem nested_mem {D : Finset ℕ} {T : Finset Arc} {cuts : List Arc}
    (h : Nested D T cuts) {e : Arc} (he : e ∈ cuts) : e ∈ T := by
  induction cuts generalizing D T with
  | nil => simp at he
  | cons c cs ih =>
    rcases List.mem_cons.mp he with rfl|ht
    · exact h.1
    · exact (Finset.mem_filter.mp (ih h.2 ht)).1

def UniqueRegions (wc : ℕ → ℕ → Prop) (D : Finset ℕ) (T : Finset Arc) : List Arc → Prop
  | [] => Unique (Legal wc D) T
  | c :: rest => UniqueRegions wc (interior D c) (restrict (interior D c) T) rest ∧
      Unique (Legal wc (exterior D c)) (restrict (exterior D c) T)

/-- The complete regional uniqueness equivalence for any finite nested list
of target chords contained in every maximum, including the empty list. -/
theorem nested_regional_iff {wc : ℕ → ℕ → Prop} {D : Finset ℕ}
    {T : Finset Arc} {cuts : List Arc} (good : Legal wc D T) (chain : Nested D T cuts)
    (forced : ∀ M, Maximum (Legal wc D) M → ∀ c ∈ cuts, c ∈ M) :
    Unique (Legal wc D) T ↔ UniqueRegions wc D T cuts := by
  induction cuts generalizing D T with
  | nil => rfl
  | cons c rest ih =>
    have hit : c ∈ T := chain.1
    have innerChain := chain.2
    have fixed : ∀ M, Maximum (Legal wc D) M → c ∈ M :=
      fun M m => forced M m c (by simp)
    have innerForced (I : Finset Arc) (mi : Maximum (Legal wc (interior D c)) I)
        (e : Arc) (he : e ∈ rest) : e ∈ I := by
      obtain ⟨O,mo⟩ := maximum_exists wc (exterior D c)
      have joinedMax := join_maxima fixed mi mo
      have ej := forced _ joinedMax e (List.mem_cons_of_mem _ he)
      have region := (Finset.mem_filter.mp (nested_mem innerChain he)).2
      have projection := (joined (good.1.1 _ hit).1 (good.1.1 _ hit).2 (good.2 _ hit) mi.1 mo.1).2.2.1
      have inside : e ∈ restrict (interior D c) (join c I O) := Finset.mem_filter.mpr ⟨ej,region⟩
      rwa [projection] at inside
    have innerEquiv := ih (restricted good _) innerChain innerForced
    rw [regional_iff good hit fixed,innerEquiv]
    rfl

#print axioms maximum_exists
#print axioms joined
#print axioms regional_iff
#print axioms join_maxima
#print axioms nested_regional_iff
end WCRegions
