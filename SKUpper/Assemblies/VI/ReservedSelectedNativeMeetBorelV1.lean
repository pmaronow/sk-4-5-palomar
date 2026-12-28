module
public import SKUpper.Assemblies.VI.ReservedSelectedNativeCoefficientBorelV1
import all SKUpper.Assemblies.VI.ReservedSelectedNativeCoefficientBorelV1

public section
noncomputable section
open MeasureTheory Set FourPapersCommon QuantitativePaper

namespace SKUpper.Route

open SKUpper.Marked.NativeSchedule

private theorem pairMeet_from_output_cast {k l : ℕ} (e : k = l)
    {G : OriginalTree k} {H : OriginalTree l} (hG : cast (congrArg OriginalTree e) G = H)
    {a : Fin k × Fin k} {b : Fin l × Fin l} (hPair : (Fin.cast e a.1,Fin.cast e a.2) = b) :
    pairMeet G a = pairMeet H b := by
  subst l
  have h : a = b := by simpa only [Fin.cast_refl,id_eq,Prod.mk.eta] using hPair
  rw [h,show G = H from hG]

theorem measurable_nativeClassSevenMeetsV1 {I : Type} [MeasurableSpace I] {D : Trial}
    {choices : SourceChoices D} {F : HistoryFamily I 4} (J : RowIndex choices F)
    (g : AllGeometry choices) (key : ReservedSourceKeyV2) :
    let M := fun z : J.occupied => scheduledRowMovesV1 (J.row g) z.val
    (Measurable (fun z : J.occupied => reservedOriginalMeetV2 key (M z))) ∧
    (Measurable (fun z : J.occupied => let X := (M z).reservedSummand
      pairMeet X.history.original (if key.originalFirst then X.second else X.first))) ∧
    Measurable (fun z : J.occupied => let X := (M z).reservedSummand
      let p := if key.originalFirst then X.second else X.first
      pairMeet X.history.original (X.original 0,p.1)) := by
  let M (z : J.occupied) := scheduledRowMovesV1 (J.row g) z.val
  let T := nativeTemplateSummandV1 J
  let H := T.history.original
  let pick (z : J.occupied) := (J.secondCell.output.history (J.lift z)).original
  have measured (a : Fin T.arity × Fin T.arity) : Measurable (fun z : J.occupied => pairMeet (pick z) a) :=
    J.measurable_fixedNativeClockV1 (observationCommonLevel H.tree (H.labels a.1) (H.labels a.2))
  let fresh := if key.originalFirst then T.second else T.first
  let original := if key.originalFirst then T.first else T.second
  have hEq (z : J.occupied) :
      let X := (M z).reservedSummand
      let f := if key.originalFirst then X.second else X.first
      reservedOriginalMeetV2 key (M z) = pairMeet (pick z) original ∧
      pairMeet X.history.original f = pairMeet (pick z) fresh ∧
      pairMeet X.history.original (X.original 0,f.1) = pairMeet (pick z) (T.original 0,fresh.1) := by
    let X := (M z).reservedSummand
    obtain ⟨e,hHistory,hOld,hFirst,hSecond⟩ := J.fixedNativeHistory_on_occupiedV1 g z
    have hx : cast (congrArg OriginalTree e) X.history.original = pick z :=
      (original_cast_eq e X.history).symm.trans (congrArg HistoryTree.original hHistory)
    change (Fin.cast e X.first.1, Fin.cast e X.first.2) = T.first at hFirst
    change (Fin.cast e X.second.1, Fin.cast e X.second.2) = T.second at hSecond
    have hOrd : (Fin.cast e (if key.originalFirst then X.first else X.second).1,
        Fin.cast e (if key.originalFirst then X.first else X.second).2) = original := by
      cases b : key.originalFirst
      · simpa only [original,b,Bool.false_eq_true,ite_false] using hSecond
      · simpa only [original,b,ite_true] using hFirst
    have hFresh : (Fin.cast e (if key.originalFirst then X.second else X.first).1,
        Fin.cast e (if key.originalFirst then X.second else X.first).2) = fresh := by
      cases b : key.originalFirst
      · simpa only [fresh,b,Bool.false_eq_true,ite_false] using hFirst
      · simpa only [fresh,b,ite_true] using hSecond
    exact ⟨pairMeet_from_output_cast e hx hOrd,pairMeet_from_output_cast e hx hFresh,
      pairMeet_from_output_cast e hx (Prod.ext (congrFun hOld 0) (congrArg Prod.fst hFresh))⟩
  refine ⟨?_,?_,?_⟩
  · change Measurable (fun z => reservedOriginalMeetV2 key (M z))
    simp_rw [fun z => (hEq z).1]
    exact measured original
  · change Measurable (fun z => let X := (M z).reservedSummand
      pairMeet X.history.original (if key.originalFirst then X.second else X.first))
    simp_rw [fun z => (hEq z).2.1]
    exact measured fresh
  · change Measurable (fun z => let X := (M z).reservedSummand
      let f := if key.originalFirst then X.second else X.first
      pairMeet X.history.original (X.original 0,f.1))
    simp_rw [fun z => (hEq z).2.2]
    exact measured (T.original 0,fresh.1)

theorem measurableSet_nativeOnStemV1 {I : Type} [MeasurableSpace I] {D : Trial}
    {choices : SourceChoices D} {F : HistoryFamily I 4} (J : RowIndex choices F)
    (g : AllGeometry choices) (key : ReservedSourceKeyV2) :
    MeasurableSet {z : J.occupied | let M := scheduledRowMovesV1 (J.row g) z.val
      let X := M.reservedSummand
      key.meet M = pairMeet X.history.original (if key.originalFirst then X.second else X.first)} := by
  have h := measurable_nativeClassSevenMeetsV1 J g key
  apply (measurableSet_le h.2.1 h.2.2).congr
  ext z
  let M := scheduledRowMovesV1 (J.row g) z.val
  let T := M.reservedSummand
  let p := if key.originalFirst then T.second else T.first
  change pairMeet T.history.original p ≤ pairMeet T.history.original (T.original 0,p.1) ↔
    key.meet M = pairMeet T.history.original p
  unfold ReservedSourceKeyV2.meet
  exact min_eq_left_iff.symm

end SKUpper.Route
