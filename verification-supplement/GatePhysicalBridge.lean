import GatePhysical
import GateRivalData
namespace RNA.GatePhysicalBridge
open RNA.Folding RNA.GeometryBridge RNA.GateCNF
set_option maxRecDepth 32768
set_option maxHeartbeats 0
def naturalArc (e : Edge) : Nat × Nat := (e.1.val,e.2.val)
private theorem ids00 : GateData.chunk0.map (List.map naturalArc) = GateRivalData.g000.map Prod.fst := by rfl
private theorem ids01 : GateData.chunk1.map (List.map naturalArc) = GateRivalData.g001.map Prod.fst := by rfl
private theorem ids02 : GateData.chunk2.map (List.map naturalArc) = GateRivalData.g002.map Prod.fst := by rfl
private theorem ids03 : GateData.chunk3.map (List.map naturalArc) = GateRivalData.g003.map Prod.fst := by rfl
private theorem ids04 : GateData.chunk4.map (List.map naturalArc) = GateRivalData.g004.map Prod.fst := by rfl
private theorem ids05 : GateData.chunk5.map (List.map naturalArc) = GateRivalData.g005.map Prod.fst := by rfl
private theorem ids06 : GateData.chunk6.map (List.map naturalArc) = GateRivalData.g006.map Prod.fst := by rfl
private theorem ids07 : GateData.chunk7.map (List.map naturalArc) = GateRivalData.g007.map Prod.fst := by rfl
private theorem ids08 : GateData.chunk8.map (List.map naturalArc) = GateRivalData.g008.map Prod.fst := by rfl
private theorem ids09 : GateData.chunk9.map (List.map naturalArc) = GateRivalData.g009.map Prod.fst := by rfl
private theorem ids10 : GateData.chunk10.map (List.map naturalArc) = GateRivalData.g010.map Prod.fst := by rfl
private theorem ids11 : GateData.chunk11.map (List.map naturalArc) = GateRivalData.g011.map Prod.fst := by rfl
private theorem ids12 : GateData.chunk12.map (List.map naturalArc) = GateRivalData.g012.map Prod.fst := by rfl
private theorem ids13 : GateData.chunk13.map (List.map naturalArc) = GateRivalData.g013.map Prod.fst := by rfl
private theorem ids14 : GateData.chunk14.map (List.map naturalArc) = GateRivalData.g014.map Prod.fst := by rfl
private theorem ids15 : GateData.chunk15.map (List.map naturalArc) = GateRivalData.g015.map Prod.fst := by rfl
private theorem ids16 : GateData.chunk16.map (List.map naturalArc) = GateRivalData.g016.map Prod.fst := by rfl
private theorem ids17 : GateData.chunk17.map (List.map naturalArc) = GateRivalData.g017.map Prod.fst := by rfl
private theorem ids18 : GateData.chunk18.map (List.map naturalArc) = GateRivalData.g018.map Prod.fst := by rfl
private theorem ids19 : GateData.chunk19.map (List.map naturalArc) = GateRivalData.g019.map Prod.fst := by rfl
private theorem ids20 : GateData.chunk20.map (List.map naturalArc) = GateRivalData.g020.map Prod.fst := by rfl
private theorem ids21 : GateData.chunk21.map (List.map naturalArc) = GateRivalData.g021.map Prod.fst := by rfl
private theorem ids22 : GateData.chunk22.map (List.map naturalArc) = GateRivalData.g022.map Prod.fst := by rfl
private theorem ids23 : GateData.chunk23.map (List.map naturalArc) = GateRivalData.g023.map Prod.fst := by rfl
private theorem ids24 : GateData.chunk24.map (List.map naturalArc) = GateRivalData.g024.map Prod.fst := by rfl
private theorem ids25 : GateData.chunk25.map (List.map naturalArc) = GateRivalData.g025.map Prod.fst := by rfl
private theorem ids26 : GateData.chunk26.map (List.map naturalArc) = GateRivalData.g026.map Prod.fst := by rfl
private theorem ids27 : GateData.chunk27.map (List.map naturalArc) = GateRivalData.g027.map Prod.fst := by rfl
private theorem ids28 : GateData.chunk28.map (List.map naturalArc) = GateRivalData.g028.map Prod.fst := by rfl
private theorem ids29 : GateData.chunk29.map (List.map naturalArc) = GateRivalData.g029.map Prod.fst := by rfl
private theorem ids30 : GateData.chunk30.map (List.map naturalArc) = GateRivalData.g030.map Prod.fst := by rfl
private theorem ids31 : GateData.chunk31.map (List.map naturalArc) = GateRivalData.g031.map Prod.fst := by rfl
private theorem ids32 : GateData.chunk32.map (List.map naturalArc) = GateRivalData.g032.map Prod.fst := by rfl
private theorem ids33 : GateData.chunk33.map (List.map naturalArc) = GateRivalData.g033.map Prod.fst := by rfl
private theorem ids34 : GateData.chunk34.map (List.map naturalArc) = GateRivalData.g034.map Prod.fst := by rfl
private theorem ids35 : GateData.chunk35.map (List.map naturalArc) = GateRivalData.g035.map Prod.fst := by rfl
private theorem ids36 : GateData.chunk36.map (List.map naturalArc) = GateRivalData.g036.map Prod.fst := by rfl
private theorem ids37 : GateData.chunk37.map (List.map naturalArc) = GateRivalData.g037.map Prod.fst := by rfl
private theorem ids38 : GateData.chunk38.map (List.map naturalArc) = GateRivalData.g038.map Prod.fst := by rfl
private theorem ids39 : GateData.chunk39.map (List.map naturalArc) = GateRivalData.g039.map Prod.fst := by rfl
private theorem ids40 : GateData.chunk40.map (List.map naturalArc) = GateRivalData.g040.map Prod.fst := by rfl
private theorem ids41 : GateData.chunk41.map (List.map naturalArc) = GateRivalData.g041.map Prod.fst := by rfl
private theorem ids42 : GateData.chunk42.map (List.map naturalArc) = GateRivalData.g042.map Prod.fst := by rfl
private theorem ids43 : GateData.chunk43.map (List.map naturalArc) = GateRivalData.g043.map Prod.fst := by rfl
private theorem ids44 : GateData.chunk44.map (List.map naturalArc) = GateRivalData.g044.map Prod.fst := by rfl
private theorem ids45 : GateData.chunk45.map (List.map naturalArc) = GateRivalData.g045.map Prod.fst := by rfl
private theorem ids46 : GateData.chunk46.map (List.map naturalArc) = GateRivalData.g046.map Prod.fst := by rfl
private theorem ids47 : GateData.chunk47.map (List.map naturalArc) = GateRivalData.g047.map Prod.fst := by rfl
private theorem ids48 : GateData.chunk48.map (List.map naturalArc) = GateRivalData.g048.map Prod.fst := by rfl
private theorem ids49 : GateData.chunk49.map (List.map naturalArc) = GateRivalData.g049.map Prod.fst := by rfl
private theorem ids50 : GateData.chunk50.map (List.map naturalArc) = GateRivalData.g050.map Prod.fst := by rfl
private theorem ids51 : GateData.chunk51.map (List.map naturalArc) = GateRivalData.g051.map Prod.fst := by rfl
private theorem ids52 : GateData.chunk52.map (List.map naturalArc) = GateRivalData.g052.map Prod.fst := by rfl
private theorem ids53 : GateData.chunk53.map (List.map naturalArc) = GateRivalData.g053.map Prod.fst := by rfl
private theorem ids54 : GateData.chunk54.map (List.map naturalArc) = GateRivalData.g054.map Prod.fst := by rfl
private theorem ids55 : GateData.chunk55.map (List.map naturalArc) = GateRivalData.g055.map Prod.fst := by rfl
private theorem ids56 : GateData.chunk56.map (List.map naturalArc) = GateRivalData.g056.map Prod.fst := by rfl
private theorem ids57 : GateData.chunk57.map (List.map naturalArc) = GateRivalData.g057.map Prod.fst := by rfl
private theorem ids58 : GateData.chunk58.map (List.map naturalArc) = GateRivalData.g058.map Prod.fst := by rfl
private theorem ids59 : GateData.chunk59.map (List.map naturalArc) = GateRivalData.g059.map Prod.fst := by rfl
private theorem ids60 : GateData.chunk60.map (List.map naturalArc) = GateRivalData.g060.map Prod.fst := by rfl
private theorem ids61 : GateData.chunk61.map (List.map naturalArc) = GateRivalData.g061.map Prod.fst := by rfl
private theorem ids62 : GateData.chunk62.map (List.map naturalArc) = GateRivalData.g062.map Prod.fst := by rfl
private theorem ids63 : GateData.chunk63.map (List.map naturalArc) = GateRivalData.g063.map Prod.fst := by rfl
private theorem ids64 : GateData.chunk64.map (List.map naturalArc) = GateRivalData.g064.map Prod.fst := by rfl
private theorem ids65 : GateData.chunk65.map (List.map naturalArc) = GateRivalData.g065.map Prod.fst := by rfl
private theorem ids66 : GateData.chunk66.map (List.map naturalArc) = GateRivalData.g066.map Prod.fst := by rfl
private theorem ids67 : GateData.chunk67.map (List.map naturalArc) = GateRivalData.g067.map Prod.fst := by rfl
private theorem ids68 : GateData.chunk68.map (List.map naturalArc) = GateRivalData.g068.map Prod.fst := by rfl
private theorem ids69 : GateData.chunk69.map (List.map naturalArc) = GateRivalData.g069.map Prod.fst := by rfl
private theorem ids70 : GateData.chunk70.map (List.map naturalArc) = GateRivalData.g070.map Prod.fst := by rfl
private theorem ids71 : GateData.chunk71.map (List.map naturalArc) = GateRivalData.g071.map Prod.fst := by rfl
private theorem ids72 : GateData.chunk72.map (List.map naturalArc) = GateRivalData.g072.map Prod.fst := by rfl
private theorem ids73 : GateData.chunk73.map (List.map naturalArc) = GateRivalData.g073.map Prod.fst := by rfl
private theorem ids74 : GateData.chunk74.map (List.map naturalArc) = GateRivalData.g074.map Prod.fst := by rfl
private theorem ids75 : GateData.chunk75.map (List.map naturalArc) = GateRivalData.g075.map Prod.fst := by rfl
/-- The SAT and geometry records have identical site indices, chord order and cut order. -/
theorem identical_cuts : GateData.cuts.map (List.map naturalArc) = GateRivalData.cuts := by
  unfold GateData.cuts GateRivalData.cuts GateRivalData.records
  rw [List.map_flatten,List.map_flatten]
  simp only [GateRivalData.groups,List.map_cons,List.map_nil,ids00,ids01,ids02,ids03,ids04,ids05,ids06,ids07,ids08,ids09,ids10,ids11,ids12,ids13,ids14,ids15,ids16,ids17,ids18,ids19,ids20,ids21,ids22,ids23,ids24,ids25,ids26,ids27,ids28,ids29,ids30,ids31,ids32,ids33,ids34,ids35,ids36,ids37,ids38,ids39,ids40,ids41,ids42,ids43,ids44,ids45,ids46,ids47,ids48,ids49,ids50,ids51,ids52,ids53,ids54,ids55,ids56,ids57,ids58,ids59,ids60,ids61,ids62,ids63,ids64,ids65,ids66,ids67,ids68,ids69,ids70,ids71,ids72,ids73,ids74,ids75]

private theorem table_sound : ∀ e : Edge, GateRivalData.targetArc e.1.val e.2.val = true → e ∈ GateData.target := by
  have checked : ∀ a b : Fin 93, GateRivalData.targetArc a.val b.val = true → (a,b) ∈ GateData.target := by decide
  rintro ⟨a,b⟩
  exact checked a b

private theorem targetOK (word : Nat → Site)
    (good : ∀ e ∈ GateData.target, (word e.1.val).1 = complement (word e.2.val).1)
    {a b : Nat} (allowed : GateRivalData.targetArc a b = true) :
    (word a).1 = complement (word b).1 := by
  have h : b<93 ∧ (GateRivalData.targetMate[a]?.getD 93) = b := by
    simpa [GateRivalData.targetArc] using allowed
  have ha : a<93 := by
    by_cases ha : a<93
    · exact ha
    · have length : GateRivalData.targetMate.size = 93 := by decide
      have none := Array.getElem?_eq_none (xs:=GateRivalData.targetMate) (i:=a) (by omega)
      rw [none] at h
      simp at h
      omega
  let e : Edge := (⟨a,ha⟩,⟨b,h.1⟩)
  exact good e (table_sound e allowed)

/-- Every physical design of the 93-position gate avoids every one of the 1,212
    specific rival cuts in the canonical SAT formula. -/
theorem design_avoids_cuts (word : Nat → Site)
    (design : PhysicalDesign word 0 93 33 (RNA.Witness93.word.map Prod.snd)) :
    ∀ c ∈ GateData.cuts, ∃ e ∈ c, (word e.1.val).1 ≠ complement (word e.2.val).1 := by
  have compat := GatePhysical.target_compatible word design
  intro c member
  by_cases bad : ∃ e ∈ c, (word e.1.val).1 ≠ complement (word e.2.val).1
  · exact bad
  · have present : c.map naturalArc ∈ GateRivalData.cuts := by
      rw [←identical_cuts]
      exact List.mem_map.mpr ⟨c,member,rfl⟩
    have together : ∀ {a b}, (a,b) ∈ c.map naturalArc → (word a).1 = complement (word b).1 := by
      intro a b member'
      obtain ⟨⟨i,j⟩,inside,match'⟩ := List.mem_map.mp member'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj match'
      by_cases ok : (word i.val).1 = complement (word j.val).1
      · exact ok
      · exact (bad ⟨(i,j),inside,ok⟩).elim
    exact (GateRivalData.cut_excludes_design present word (targetOK word compat) together design).elim

/-- The only external proof input is UNSAT of the defined CNF. Target compatibility
    and avoidance of every competing fold are derived from physical unique optimality. -/
theorem gate_of_unsat (unsat : (formula GateData.target GateData.cuts).Unsat) (word : Nat → Site)
    (design : PhysicalDesign word 0 93 33 (RNA.Witness93.word.map Prod.snd)) :
    Good (fun i => (word i.val).1) :=
  good_of_unsat GateData.target GateData.cuts unsat _ (GatePhysical.target_compatible word design)
    (design_avoids_cuts word design)

end RNA.GatePhysicalBridge
#print axioms RNA.GatePhysicalBridge.gate_of_unsat
