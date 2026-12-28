module
public import SKUpper.Definitions.Local.III.SignedSummands
public import SKUpper.Marked.ActualRow
import all SKUpper.Marked.GenealogyProtected
public import SKUpper.MarkedAdapters.PrescribedSourceAttachmentsV2

@[expose] public section
noncomputable section
open Set

namespace SKUpper.Marked
open FieldStep

def connectedAppendsOfRealized {D : Trial} {k : ℕ} (H : HistoryTree k) (hk : 0 < k)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices) : ConnectedAppends D k where
  base := H
  first := choices k H
  firstGeometry := (realized k H hk).1
  second := fun u => choices _ (u.apply (choices k H)).after
  secondGeometry := fun u =>
    (realized _ (u.apply (choices k H)).after (Nat.zero_lt_of_lt (u.apply (choices k H)).first.isLt)).1

private def tiedProtectedChoice (D : Trial) {q : Level} (hq : 0 < q) (hq1 : q < 1)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices) :
    protectedAppendsChoice D q q := by
  let J := ProtectedGenealogy.tiedHistory protectedLabels hq hq1
  refine ⟨connectedAppendsOfRealized J (by decide) choices realized, ?_, ?_, ?_, rfl⟩
  · let schedule := (protectedSchedule_antitone_iff q q).2 le_rfl
    exact ⟨schedule, ProtectedGenealogy.tiedHistory_original protectedLabels hq hq1 schedule⟩
  · exact ⟨⟨0,none,1⟩, List.mem_cons_self, rfl,rfl,rfl⟩
  · exact ⟨⟨1,none,1⟩, List.mem_cons_of_mem _ List.mem_cons_self, rfl,rfl,rfl⟩

private def strictProtectedChoice (D : Trial) {p q : Level} (hq : 0 < q) (hqp : q < p)
    (hp : p < 1) (choices : SourceChoices D) (realized : RealizedSourceChoices D choices) :
    protectedAppendsChoice D p q := by
  let H := ProtectedGenealogy.strictHistory protectedLabels hq hqp hp
  refine ⟨connectedAppendsOfRealized H (by decide) choices realized, ?_, ?_, ?_, rfl⟩
  · let schedule := (protectedSchedule_antitone_iff p q).2 hqp.le
    exact ⟨schedule, ProtectedGenealogy.strictHistory_original protectedLabels hq hqp hp schedule⟩
  · exact ⟨⟨0,none,1⟩, List.mem_cons_self, rfl,rfl,
      ProtectedGenealogy.strictHistory_early protectedLabels hq hqp hp⟩
  · exact ⟨⟨1,none,2⟩, List.mem_cons_of_mem _ List.mem_cons_self, rfl,rfl,
      ProtectedGenealogy.strictHistory_late protectedLabels hq hqp hp⟩

theorem strictTiedProtectedChoicesV2 (D : Trial) {p q : Level} (hq : 0 < q) (hqp : q < p)
    (hp : p < 1) (choices : SourceChoices D) (realized : RealizedSourceChoices D choices) :
    ∃ A : protectedAppendsChoice D p q, ∃ B : protectedAppendsChoice D q q,
      ∃ C : ExteriorCollapse p q A.val.base B.val.base, ∀ i, C.spin i = i := by
  exact ⟨strictProtectedChoice D hq hqp hp choices realized,
    tiedProtectedChoice D hq (hqp.trans hp) choices realized,
    ProtectedGenealogy.collapse protectedLabels hq hqp hp,
    ProtectedGenealogy.collapse_spin protectedLabels hq hqp hp⟩

theorem protectedAppendsChoice_nonemptyV2 (D : Trial) {p q : Level} (hq : 0 < q) (hqp : q ≤ p)
    (hp : p < 1) (choices : SourceChoices D) (realized : RealizedSourceChoices D choices) :
    Nonempty (protectedAppendsChoice D p q) ∧ Nonempty (protectedAppendsChoice D q q) := by
  refine ⟨?_,⟨tiedProtectedChoice D hq (hqp.trans_lt hp) choices realized⟩⟩
  rcases hqp.eq_or_lt with rfl | h
  · exact ⟨tiedProtectedChoice D hq hp choices realized⟩
  · exact ⟨strictProtectedChoice D hq h hp choices realized⟩

private theorem commonPrefix_of_late_and_side {c a b : List FieldStep}
    (hLate : [advance,left,advance] = c ++ a)
    (hSide : [advance,right,left,advance] = c ++ b) : c = [] ∨ c = [advance] := by
  cases c with
  | nil => exact Or.inl rfl
  | cons head tail =>
    have hhead := (List.cons.inj hLate).1
    subst head
    cases tail with
    | nil => exact Or.inr rfl
    | cons head tail =>
      have hl := (List.cons.inj (List.cons.inj hLate).2).1
      have hr := (List.cons.inj (List.cons.inj hSide).2).1
      exact FieldStep.noConfusion (hl.trans hr.symm)

private theorem tiedProtected_no_level (D : Trial) {p q : Level} (hq : 0 < q) (hqp : q < p)
    (hp : p < 1) (choices : SourceChoices D) (realized : RealizedSourceChoices D choices)
    (i : Fin ((tiedProtectedChoice D hq (hqp.trans hp) choices realized).val.base.vertices+1)) :
    (tiedProtectedChoice D hq (hqp.trans hp) choices realized).val.base.skeleton.level i ≠ p := by
  change Fin 6 at i
  fin_cases i
  · change (0 : Level) ≠ p
    exact (hq.trans hqp).ne
  · change q ≠ p
    exact hqp.ne
  all_goals
    change (1 : Level) ≠ p
    exact hp.ne'

theorem protectedChoices_without_exteriorCollapseV2 (D : Trial) {p q : Level} (hq : 0 < q)
    (hqp : q < p) (hp : p < 1) (choices : SourceChoices D) (realized : RealizedSourceChoices D choices) :
    ∃ A : protectedAppendsChoice D p q, ∃ B : protectedAppendsChoice D q q,
      IsEmpty (ExteriorCollapse p q A.val.base B.val.base) := by
  let schedule := (protectedSchedule_antitone_iff p q).2 hqp.le
  let G : OriginalTree 4 := ⟨3,protectedTree,protectedSchedule p q,⟨schedule,rfl,rfl⟩,protectedLabels⟩
  let paths : Fin 3 → List FieldStep := ![[advance],[advance,left,advance],[advance,right,left,advance]]
  have valid : ∀ i, ∃ d, fieldNodeDepth G.tree (paths i) = some d := by
    intro i
    fin_cases i
    · exact ⟨2,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨1,rfl⟩
  obtain ⟨H, hG, _, marks, _⟩ := prescribedHistoryExistenceV2 4 3 G paths (by decide) valid
  obtain ⟨M₀, _, name₀, rank₀, point₀⟩ := marks 0
  obtain ⟨M₁, _, name₁, rank₁, point₁⟩ := marks 1
  obtain ⟨M₂, _, _, _, point₂⟩ := marks 2
  have neq : M₀ ≠ M₁ := by
    intro same
    have impossible := name₀.symm.trans ((congrArg HistoryMark.name same).trans name₁)
    exact (by decide : (0 : ℕ) ≠ 1) impossible
  let S : HistoryTree 4 := { H with
    nextMark := 2
    marks := [M₀,M₁]
    marksNodup := by simp [neq]
    marksBelow := by
      intro M hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl | rfl
      · rw [name₀]; decide
      · rw [name₁]; decide
    marksNamed := by
      intro M hm N hn he
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm hn
      rcases hm with rfl | rfl <;> rcases hn with rfl | rfl <;> simp_all }
  let A : protectedAppendsChoice D p q := ⟨connectedAppendsOfRealized S (by decide) choices realized,
    ⟨schedule,hG⟩, ⟨M₀,by change M₀ ∈ [M₀,M₁]; simp, name₀,rank₀,point₀⟩,
    ⟨M₁,by change M₁ ∈ [M₀,M₁]; simp, name₁,rank₁,point₁⟩, rfl⟩
  let B := tiedProtectedChoice D hq (hqp.trans hp) choices realized
  have lateDepth : fieldNodeDepth H.original.tree [advance,left,advance] = some 1 := by
    rw [hG]
    rfl
  have sideDepth : fieldNodeDepth H.original.tree [advance,right,left,advance] = some 1 := by
    rw [hG]
    rfl
  change H.contraction.point [advance,left,advance] = _ at point₁
  change H.contraction.point [advance,right,left,advance] = _ at point₂
  have lateLevel : H.skeleton.level M₁.vertex = p := by
    have h := (H.contraction.location _ _ lateDepth).2
    rw [point₁,hG] at h
    exact h
  have sideLevel : H.skeleton.level M₂.vertex = p := by
    have h := (H.contraction.location _ _ sideDepth).2
    rw [point₂,hG] at h
    exact h
  have distinct : M₁.vertex ≠ M₂.vertex := by
    intro he
    have hall : H.contraction.point [advance,left,advance] =
        H.contraction.point [advance,right,left,advance] := by
      rw [point₁,point₂,he]
    obtain ⟨c,a,b,d,hLate,hSide,depth,level,_⟩ := H.contraction.zeroOnly _ _ _ _ lateDepth sideDepth hall
    rw [hG] at depth level
    rcases commonPrefix_of_late_and_side hLate hSide with rfl | rfl
    · have hd : d = 3 := (Option.some.inj depth).symm
      subst d
      exact (hq.trans hqp).ne level
    · have hd : d = 2 := (Option.some.inj depth).symm
      subst d
      exact hqp.ne level
  refine ⟨A,B,⟨fun C => ?_⟩⟩
  have no_other (i : Fin (H.vertices+1)) (hi : i ≠ C.late) (hlevel : H.skeleton.level i = p) : False := by
    have target := C.keepLevel i
    split at target
    next h => exact hi h
    next => exact tiedProtected_no_level D hq hqp hp choices realized (C.vertex i) (target.trans hlevel)
  by_cases he : M₁.vertex = C.late
  · exact no_other M₂.vertex (fun h => distinct (he.trans h.symm)) sideLevel
  · exact no_other M₁.vertex he lateLevel

end SKUpper.Marked
