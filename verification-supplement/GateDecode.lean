import GateExtension

/-! Decode arbitrary sequences on the printed clause into its freely decorated branches. -/
namespace RNA.GateDecode
open RNA.Folding RNA.GeometryBridge RNA.GateExtension
open RNA.GateRivals (Tree)

def cat : Tree → Tree → Tree
  | .empty, b => b
  | .skip a, b => .skip (cat a b)
  | .pair i a, b => .pair i (cat a b)

private def read : Nat → List Tok → Tree × List Tok
  | 0, ts => (.empty,ts)
  | _+1, [] => (.empty,[])
  | _+1, .cl::ts => (.empty,.cl::ts)
  | f+1, .dot::ts => let (u,r) := read f ts; (.skip u,r)
  | f+1, .op::ts =>
    let (u,r) := read f ts
    match r with
    | .cl::vs => let (v,s) := read f vs; (.pair u v,s)
    | _ => (.empty,.op::ts)

private theorem parse_tags (tr : Tree) (k : Nat) (room : tr.size < k) (s : List Tok)
    (boundary : s=[] ∨ ∃ r, s=.cl::r) : read k (tr.tags++s)=(tr,s) := by
  induction tr generalizing k s with
  | empty =>
    cases k
    · omega
    · rcases boundary with rfl | ⟨r,rfl⟩ <;> rfl
  | skip tr ih =>
    cases k with
    | zero => omega
    | succ k =>
      change (let (u,r) := read k (tr.tags++s); (Tree.skip u,r)) = _
      rw [ih k (by change tr.size+1 < k+1 at room; omega) s boundary]
  | pair i r ihI ihR =>
    cases k with
    | zero => omega
    | succ k =>
      change i.size + (r.size+1) + 1 < k+1 at room
      simp only [Tree.tags,List.cons_append,List.append_assoc]
      simp only [read, ihI k (by omega) (.cl::(r.tags++s)) (Or.inr ⟨_,rfl⟩),
        ihR k (by omega) s boundary]

theorem tree_trace_injective {a b : Tree} (h : a.tags=b.tags) : a=b := by
  have left := parse_tags a (a.size+b.size+1) (by omega) [] (Or.inl rfl)
  have right := parse_tags b (a.size+b.size+1) (by omega) [] (Or.inl rfl)
  rw [h,right] at left
  exact (congrArg Prod.fst left).symm

inductive D where
  | z
  | dot (p : Base) (rest : D)
  | pair (p : Base) (inside rest : D)

def D.shape : D → Tree
  | .z => .empty
  | .dot _ r => .skip r.shape
  | .pair _ i r => .pair i.shape r.shape

def D.sites : D → List Site
  | .z => []
  | .dot p r => GateExtension.dot p :: r.sites
  | .pair p i r => op p :: (i.sites ++ cl p :: r.sites)

def D.cat : D → D → D
  | .z,b => b
  | .dot p a,b => .dot p (D.cat a b)
  | .pair p i a,b => .pair p i (D.cat a b)

@[simp] theorem cat_shape (a b : D) : (a.cat b).shape = cat a.shape b.shape := by
  induction a with
  | z => rfl
  | dot p a ih => simp [D.cat,D.shape,cat,ih]
  | pair p i a _ ih => simp [D.cat,D.shape,cat,ih]

@[simp] theorem cat_sites (a b : D) : (a.cat b).sites = a.sites ++ b.sites := by
  induction a with
  | z => rfl
  | dot p a ih => simp [D.cat,D.sites,ih]
  | pair p i a _ ih => simp [D.cat,D.sites,ih,List.append_assoc]

@[simp] theorem tree_tags_match (a : D) : a.shape.tags=a.sites.map Prod.snd := by
  induction a with
  | z => rfl
  | dot p a ih => simp [D.shape,D.sites,Tree.tags,ih,GateExtension.dot]
  | pair p i a hi ha => simp [D.shape,D.sites,Tree.tags,hi,ha,op,cl]

private theorem parse_to_decoration (f : Fold w tags k d) :
    ∃ tr : D, tr.shape.tags=tags ∧ tr.sites.map Prod.fst = w.map Prod.fst := by
  induction f with
  | empty => exact ⟨.z,rfl,rfl⟩
  | skip s tail ih =>
    obtain ⟨r,ht,hb⟩ := ih
    exact ⟨.dot s.1 r,congrArg (List.cons Tok.dot) ht,congrArg (List.cons s.1) hb⟩
  | pair s t hp inside outside ih₁ ih₂ =>
    obtain ⟨i,ti,bi⟩ := ih₁
    obtain ⟨r,tr,br⟩ := ih₂
    have cb : complement s.1=t.1 := by rw [hp]; cases t.1 <;> rfl
    refine ⟨.pair s.1 i r,?_,?_⟩
    · simp [D.shape,Tree.tags,ti,tr]
    · simp [D.sites,op,cl,bi,br,cb]

private theorem unpair {v : D} (h : v.shape=Tree.pair a b) :
    ∃ p u w, v=D.pair p u w ∧ u.shape=a ∧ w.shape=b := by
  cases v <;> simp_all [D.shape] <;> grind

private theorem undot {v : D} (h : v.shape=Tree.skip a) :
    ∃ p w, v=D.dot p w ∧ w.shape=a := by
  cases v <;> simp_all [D.shape] <;> grind

private theorem unempty {q : D} (h : q.shape=Tree.empty) : q=.z := by
  cases q <;> simp_all [D.shape]

private theorem uncat (a : Tree) (b : Tree) (q : D) (h : q.shape=cat a b) :
    ∃ u v : D, q=u.cat v ∧ u.shape=a ∧ v.shape=b := by
  induction a generalizing q with
  | empty => exact ⟨.z,q,rfl,rfl,h⟩
  | skip a ih =>
    obtain ⟨p,w,rfl,hs⟩ := undot h
    obtain ⟨u,v,rfl,hu,hv⟩ := ih w hs
    exact ⟨.dot p u,v,rfl,congrArg Tree.skip hu,hv⟩
  | pair i a _ ih =>
    obtain ⟨p,u,w,rfl,hi,hs⟩ := unpair h
    obtain ⟨k,v,rfl,hk,hv⟩ := ih w hs
    exact ⟨.pair p u k,v,rfl,by simp [D.shape,hi,hk],hv⟩

def dotRun : List Base → D
  | [] => .z
  | d::ds => .dot d (dotRun ds)

@[simp] private theorem dotRun_sites (ds : List Base) : (dotRun ds).sites=ds.map GateExtension.dot := by
  induction ds <;> simp_all [dotRun,D.sites]

private theorem match_dots (ds : List Base) (r : D) (h : r.shape=(dotRun ds).shape) :
    ∃ xs, xs.length=ds.length ∧ r=dotRun xs := by
  induction ds generalizing r with
  | nil => exact ⟨[],rfl,unempty h⟩
  | cons d ds ih =>
    obtain ⟨x,tail,rfl,e⟩ := undot h
    obtain ⟨xs,len,rfl⟩ := ih tail e
    exact ⟨x::xs,congrArg Nat.succ len,rfl⟩

def armTree : Arm → D
  | .tip p e ds => .pair p ((dotRun ds).cat (.dot e .z)) .z
  | .layer p e inner => .pair p ((armTree inner).cat (.dot e .z)) .z

@[simp] theorem arm_sites (a : Arm) : (armTree a).sites=a.word := by
  induction a with
  | tip p e ds => simp [armTree,D.sites,Arm.word,List.append_assoc]
  | layer p e inner ih => simp [armTree,D.sites,Arm.word,ih,List.append_assoc]

private theorem reconstruct_arm (model : Arm) (q : D) (h : q.shape=(armTree model).shape) :
    ∃ a : Arm, q=armTree a ∧ a.coreScore=model.coreScore ∧ a.terminal=model.terminal := by
  induction model generalizing q with
  | tip p e ds =>
    obtain ⟨x,i,r,rfl,hi,hr⟩ := unpair h
    obtain rfl := unempty hr
    rw [cat_shape] at hi
    obtain ⟨part,marker,rfl,ha,hb⟩ := uncat _ _ i hi
    obtain ⟨m,t,rfl,ht⟩ := undot hb
    obtain rfl := unempty ht
    obtain ⟨xs,hl,rfl⟩ := match_dots ds part ha
    exact ⟨.tip x m xs,rfl,rfl,congrArg Nat.succ hl⟩
  | layer p e inner ih =>
    obtain ⟨x,i,r,rfl,hi,hr⟩ := unpair h
    obtain rfl := unempty hr
    rw [cat_shape] at hi
    obtain ⟨part,marker,rfl,ha,hb⟩ := uncat _ _ i hi
    obtain ⟨m,t,rfl,ht⟩ := undot hb
    obtain rfl := unempty ht
    obtain ⟨new,rfl,hh,ht'⟩ := ih part ha
    exact ⟨.layer x m new,rfl,congrArg Nat.succ hh,ht'⟩

end RNA.GateDecode

namespace RNA.GateDecode
open RNA.Folding RNA.GeometryBridge RNA.GateExtension
open RNA.GateRivals (Tree)

private def sideTree (f : Frame) : D :=
  .pair f.x (.dot f.mark₁ (.dot f.mark₂ .z)) (.pair f.y (.dot f.mark₃ .z) .z)

private def frameTree (f : Frame) (u : D) : D :=
  .pair f.a (.pair f.b (.pair f.c (.dot f.mark₀
    (.pair f.d (.pair f.e (u.cat (sideTree f)) (.dot f.mark₄ .z)) .z)) .z) .z) .z

@[simp] private theorem frame_sites (f : Frame) (u : D) :
    (frameTree f u).sites=f.fill u.sites := by
  simp [frameTree,sideTree,D.sites,Frame.fill,Frame.side,enclose,List.append_assoc]

private theorem reconstruct_frame (f : Frame) (u q : D) (h : q.shape=(frameTree f u).shape) :
    ∃ (f' : Frame) (v : D), q=frameTree f' v ∧ v.shape=u.shape := by
  obtain ⟨a,A,outA,rfl,hA,h0⟩ := unpair h
  obtain rfl := unempty h0
  obtain ⟨b,B,outB,rfl,hB,h0⟩ := unpair hA
  obtain rfl := unempty h0
  obtain ⟨c,C,outC,rfl,hC,h0⟩ := unpair hB
  obtain rfl := unempty h0
  obtain ⟨m₀,E,rfl,hE⟩ := undot hC
  obtain ⟨d,Din,outD,rfl,hD,h0⟩ := unpair hE
  obtain rfl := unempty h0
  obtain ⟨e,I,F,rfl,hI,hF⟩ := unpair hD
  obtain ⟨m₄,Z,rfl,hZ⟩ := undot hF
  obtain rfl := unempty hZ
  rw [cat_shape] at hI
  obtain ⟨v,side,rfl,hv,hs⟩ := uncat _ _ I hI
  obtain ⟨x,P,Q,rfl,hP,hQ⟩ := unpair hs
  obtain ⟨m₁,P',rfl,hP'⟩ := undot hP
  obtain ⟨m₂,Z,rfl,hZ⟩ := undot hP'
  obtain rfl := unempty hZ
  obtain ⟨y,R,Z,rfl,hR,hZ⟩ := unpair hQ
  obtain rfl := unempty hZ
  obtain ⟨m₃,Z,rfl,hZ⟩ := undot hR
  obtain rfl := unempty hZ
  exact ⟨⟨a,b,c,d,e,x,y,m₀,m₁,m₂,m₃,m₄⟩,v,rfl,hv⟩

private theorem to_window (a : Arm) (h : 3≤a.coreScore) : ∃ w : Window, w.arm=a := by
  cases a with
  | tip => simp [Arm.coreScore] at h
  | layer p e b =>
    cases b with
    | tip => simp [Arm.coreScore] at h
    | layer q f c =>
      cases c with
      | tip => simp [Arm.coreScore] at h
      | layer r g t => exact ⟨⟨p,e,q,f,r,g,t⟩,rfl⟩

def branchTree (b : Branch) : D := frameTree b.frame (armTree b.window.arm)

@[simp] theorem branch_sites (b : Branch) : (branchTree b).sites=b.long := by
  simp [branchTree,Branch.long]

private theorem reconstruct_branch (b : Branch) (q : D) (h : q.shape=(branchTree b).shape) :
    ∃ v : Branch, q=branchTree v ∧ v.window.arm.coreScore=b.window.arm.coreScore ∧
      v.window.arm.terminal=b.window.arm.terminal := by
  obtain ⟨frame,inner,rfl,hi⟩ := reconstruct_frame b.frame (armTree b.window.arm) q h
  obtain ⟨arm,rfl,hh,ht⟩ := reconstruct_arm b.window.arm inner hi
  have high : 3 ≤ arm.coreScore := by rw [hh]; simp [Window.arm,Arm.coreScore]
  obtain ⟨window,hw⟩ := to_window arm high
  subst arm
  exact ⟨⟨frame,window⟩,rfl,hh,ht⟩

def sameSizes (v b : Branch) : Prop :=
  v.window.arm.coreScore=b.window.arm.coreScore ∧ v.window.arm.terminal=b.window.arm.terminal

/-- Decode any alphabet word that admits the target trace. No bases are prescribed.
    The reconstruction consumes every occurrence of an input base, including closers. -/
theorem decode_parse (a b c : Branch) (f : Fold w ((longClause a b c).map Prod.snd) k d) :
    ∃ x y z : Branch, (longClause x y z).map Prod.fst=w.map Prod.fst ∧
      (longClause x y z).map Prod.snd=(longClause a b c).map Prod.snd ∧
      sameSizes x a ∧ sameSizes y b ∧ sameSizes z c := by
  obtain ⟨tr,trace,bases⟩ := parse_to_decoration f
  let model := ((branchTree a).cat (branchTree b)).cat (branchTree c)
  have model_sites : model.sites=longClause a b c := by simp [model,longClause]
  have eq : tr.shape=model.shape := by
    apply tree_trace_injective
    rw [tree_tags_match model,model_sites]
    exact trace
  change tr.shape = (((branchTree a).cat (branchTree b)).cat (branchTree c)).shape at eq
  rw [cat_shape,cat_shape] at eq
  obtain ⟨part,t₃,rfl,hab,hc⟩ := uncat _ _ tr eq
  obtain ⟨t₁,t₂,rfl,ha,hb⟩ := uncat _ _ part hab
  obtain ⟨x,rfl,sx,tx⟩ := reconstruct_branch a t₁ ha
  obtain ⟨y,rfl,sy,ty⟩ := reconstruct_branch b t₂ hb
  obtain ⟨z,rfl,sz,tz⟩ := reconstruct_branch c t₃ hc
  refine ⟨x,y,z,?_,?_,⟨sx,tx⟩,⟨sy,ty⟩,⟨sz,tz⟩⟩
  · simpa [longClause] using bases
  · rw [tree_tags_match] at trace
    simpa [longClause] using trace

end RNA.GateDecode

namespace RNA.GateDecode
open RNA.Folding RNA.GeometryBridge RNA.GateExtension

/-- The input is an arbitrary, unannotated finite string of RNA bases. -/
def rawSite (raw : List Base) : Nat → Site := atSite (raw.map GateExtension.dot)

private theorem raw_slice (raw : List Base) :
    (slice (rawSite raw) 0 raw.length).map Prod.fst = raw := by
  have shift (f : Nat → Site) (s n : Nat) : slice f (s+1) n = slice (fun i => f (i+1)) s n := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih => simp [slice,ih]
  induction raw with
  | nil => rfl
  | cons x xs ih =>
    change x :: (slice (rawSite (x::xs)) 1 xs.length).map Prod.fst = x :: xs
    rw [shift]
    exact congrArg (List.cons x) ih

private theorem atSite_base (w : List Site) (i : Nat) :
    (atSite w i).1 = (w.map Prod.fst)[i]?.getD .A := by
  induction i generalizing w with
  | zero => cases w <;> rfl
  | succ i ih => cases w with
    | nil => rfl
    | cons x xs => exact ih xs

private theorem same_bases_design (w v : Nat → Site) (eq : ∀ i, (w i).1=(v i).1)
    (h : PhysicalDesign w s n p tags) : PhysicalDesign v s n p tags := by
  obtain ⟨T,tc,ct,tags',score,unique⟩ := h
  refine ⟨T,tc,?_,tags',score,?_⟩
  · intro a b e
    rw [←eq,←eq]; exact ct e
  · intro rival rc cr enough
    have old : ∀ {a b}, rival.edge a b → (w a).1=complement (w b).1 := by
      intro a b e; rw [eq,eq]; exact cr e
    exact unique rival rc old enough

def Rules (a b c : Branch) : Prop :=
  Conforms a.window.p₁ a.window.arm ∧ Conforms a.window.p₁ b.window.arm ∧
  Conforms a.window.p₁ c.window.arm ∧
  (a.window.arm.mark ≠ b.window.arm.mark ∨ a.window.arm.mark ≠ c.window.arm.mark)

/-- For any input base list on a clause trace, designability recovers all the free
    branch labels and the gate constraints, with the original three sizes preserved. -/
theorem arbitrary_input (a b c : Branch) (raw : List Base)
    (design : PhysicalDesign (rawSite raw) 0 raw.length (weight (longClause a b c))
                ((longClause a b c).map Prod.snd)) :
    ∃ x y z : Branch, (longClause x y z).map Prod.fst=raw ∧
      sameSizes x a ∧ sameSizes y b ∧ sameSizes z c ∧ Rules x y z := by
  have oldDesign := design
  obtain ⟨T,tc,valid,tags,_,_⟩ := design
  have closed : ClosedOn T 0 raw.length := fun _ _ e => tc (T.symm e)
  obtain ⟨k,d,f⟩ := matching_has_parse T (rawSite raw) valid _ _ closed
  rw [tags] at f
  obtain ⟨x,y,z,bases,labels,hx,hy,hz⟩ := decode_parse a b c f
  rw [raw_slice] at bases
  have len : (longClause x y z).length=raw.length := by
    have := congrArg List.length bases
    simpa using this
  have wt : weight (longClause x y z)=weight (longClause a b c) := congrArg (List.count Tok.op) labels
  have eq : ∀ i, (rawSite raw i).1=(atSite (longClause x y z) i).1 := by
    intro i
    simp [rawSite,atSite_base,bases,GateExtension.dot,Function.comp_def]
  have transferred := same_bases_design (rawSite raw) _ eq oldDesign
  rw [←len,←wt,←labels] at transferred
  exact ⟨x,y,z,bases,hx,hy,hz,physical_arbitrary_gate x y z transferred⟩

private def dummyArm (t : Nat) : Nat → Arm
  | 0 => .tip .A .C (List.replicate t .C)
  | h+1 => .layer .A .C (dummyArm t h)

private def dummyBranch (h t : Nat) : Branch :=
  ⟨⟨.A,.A,.A,.A,.A,.A,.A,.C,.C,.C,.C,.C⟩,⟨.A,.C,.A,.C,.A,.C,dummyArm t h⟩⟩

private theorem dummy_sizes (h t : Nat) :
    (dummyBranch h t).window.arm.coreScore=h+3 ∧ (dummyBranch h t).window.arm.terminal=t+1 := by
  have sizes : (dummyArm t h).coreScore=h ∧ (dummyArm t h).terminal=t+1 := by
    induction h with
    | zero => simp [dummyArm,Arm.coreScore,Arm.terminal]
    | succ h ih => simp [dummyArm,Arm.coreScore,Arm.terminal,ih.1,ih.2]
  simpa [dummyBranch,Window.arm,Arm.coreScore,Arm.terminal] using sizes

/-- Unconditional gate necessity on arbitrary serialized inputs for the manuscript's
    own constructor. The three heights are h1+4, h2+4, h3+4, and the terminal run is t+1.
    The result identifies every input nucleotide with its corresponding branch label. -/
theorem raw_printed_gate (h₁ h₂ h₃ t : Nat) (raw : List Base)
    (design : let tags := RNA.Construction.clause (h₁+3,h₂+3,h₃+3) (t+1)
              PhysicalDesign (rawSite raw) 0 raw.length (tags.count .op) tags) :
    ∃ x y z : Branch, (longClause x y z).map Prod.fst=raw ∧
      x.window.arm.coreScore=h₁+3 ∧ y.window.arm.coreScore=h₂+3 ∧ z.window.arm.coreScore=h₃+3 ∧
      x.window.arm.terminal=t+1 ∧ y.window.arm.terminal=t+1 ∧ z.window.arm.terminal=t+1 ∧
      Rules x y z := by
  let a := dummyBranch h₁ t
  let b := dummyBranch h₂ t
  let c := dummyBranch h₃ t
  have sa := dummy_sizes h₁ t
  have sb := dummy_sizes h₂ t
  have sc := dummy_sizes h₃ t
  have shape : (longClause a b c).map Prod.snd = RNA.Construction.clause (h₁+3,h₂+3,h₃+3) (t+1) := by
    have e := clause_is_printed a b c (t+1) sa.2 sb.2 sc.2
    simpa only [a,b,c,sa.1,sb.1,sc.1] using e
  have phys : PhysicalDesign (rawSite raw) 0 raw.length (weight (longClause a b c))
                ((longClause a b c).map Prod.snd) := by
    unfold weight
    rw [shape]; exact design
  obtain ⟨x,y,z,base,hx,hy,hz,ru⟩ := arbitrary_input a b c raw phys
  exact ⟨x,y,z,base,hx.1.trans sa.1,hy.1.trans sb.1,hz.1.trans sc.1,
    hx.2.trans sa.2,hy.2.trans sb.2,hz.2.trans sc.2,ru⟩

end RNA.GateDecode
#print axioms RNA.GateDecode.decode_parse
#print axioms RNA.GateDecode.raw_printed_gate
