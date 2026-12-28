module
public import SKUpper.Assemblies.VI.ReservedSelectedNativeHistoryV1
import all SKUpper.Marked.NativeMoveSchedule

public section
noncomputable section
open MeasureTheory Set

namespace SKUpper.Route

open SKUpper.Marked.NativeSchedule

private def originCode : TestedOrigin → TestedOrigin
  | .drawn n _ => .drawn n 0
  | o => o

private theorem componentClass_originCode (s : Bool) (a b : TestedOrigin)
    (l r : OverlapPart) (p : ProtectedPart) :
    componentClass s (originCode a) (originCode b) l r p = componentClass s a b l r p := by
  cases a <;> cases b <;> rfl

private theorem transportHistory_originCode {k : ℕ} (H : HistoryTree k) (e : Level ≃o Level)
    (ranks : ℕ → ℝ) (ab : Fin k × Fin k) :
    originCode ((transportHistory H e ranks).testedOrigin ab) = originCode (H.testedOrigin ab) := by
  have hv : (transportHistory H e ranks).testedVertex ab = H.testedVertex ab := rfl
  simp only [HistoryTree.testedOrigin,hv]

  rw [List.find?_map]
  have pred : ((fun M : HistoryMark H.vertices => decide (M.vertex = H.testedVertex ab)) ∘
      shiftMark ranks) = fun M => decide (M.vertex = H.testedVertex ab) := rfl
  rw [pred]
  cases hh : H.marks.find? (fun M => decide (M.vertex = H.testedVertex ab)) with
  | none => rfl
  | some M =>
    cases M with
    | mk n opt i => cases opt <;> rfl

private theorem originCode_eq_of_nativeCast {k l : ℕ} (e : k = l)
    {H : HistoryTree k} {G : HistoryTree l} (h : cast (congrArg HistoryTree e) H = G)
    {a : Fin k × Fin k} {b : Fin l × Fin l} (he : (Fin.cast e a.1,Fin.cast e a.2) = b) :
    originCode (H.testedOrigin a) = originCode (G.testedOrigin b) := by
  subst l
  have hG : H = G := h
  have hp : a = b := by simpa only [Fin.cast_refl, id_eq, Prod.mk.eta] using he
  rw [hG,hp]

@[expose] def classSevenNativeMaskV1 (key : ReservedSourceKeyV2) (o f : TestedOrigin) : Prop :=
  componentClass true o f .prefix .prefix .whole = some 6 ∧
    (if key.originalFirst then !isDrawn o else isDrawn o && !isDrawn f) = true

private theorem classSevenNativeMask_code (key : ReservedSourceKeyV2) (o f : TestedOrigin) :
    classSevenNativeMaskV1 key (originCode o) (originCode f) ↔ classSevenNativeMaskV1 key o f := by
  cases o <;> cases f <;> rfl

def nativeClassOriginNameV1 : TestedOrigin → Option ℕ
  | .drawn n _ => some n
  | _ => none

private theorem originName_code (o : TestedOrigin) : nativeClassOriginNameV1 (originCode o) = nativeClassOriginNameV1 o := by
  cases o <;> rfl

variable {I : Type} [MeasurableSpace I] {D : Trial}
  {choices : SourceChoices D} {F : HistoryFamily I 4}

@[expose] def nativeTemplateSummandV1 (J : RowIndex choices F) : ConnectedSummand F.ref :=
  ⟨J.secondCell.template.arity, J.secondCell.template.after,
    J.secondCell.template.keep.spin ∘ J.firstCell.template.keep.spin,
    (J.secondCell.template.keep.spin J.firstCell.template.first,
      J.secondCell.template.keep.spin J.firstCell.template.second),
    (J.secondCell.template.first,J.secondCell.template.second)⟩

theorem classSevenNativeMask_and_name_eq_templateV1 (J : RowIndex choices F)
    (g : AllGeometry choices) (z : J.occupied) (key : ReservedSourceKeyV2) :
    let M := scheduledRowMovesV1 (J.row g) z.val
    let X := M.reservedSummand
    let Y := nativeTemplateSummandV1 J
    (classSevenNativeMaskV1 key (X.history.testedOrigin X.first) (X.history.testedOrigin X.second) ↔
      classSevenNativeMaskV1 key (Y.history.testedOrigin Y.first) (Y.history.testedOrigin Y.second)) ∧
    reservedFreshOriginNameV5 key M =
      nativeClassOriginNameV1 (Y.history.testedOrigin (if key.originalFirst then Y.second else Y.first)) := by
  let M := scheduledRowMovesV1 (J.row g) z.val
  let X := M.reservedSummand
  let Y := nativeTemplateSummandV1 J
  obtain ⟨e,hH,_,hFirst,hSecond⟩ := J.fixedNativeHistory_on_occupiedV1 g z
  let F₂ := J.secondCell.output
  let p := J.lift z
  have h₁ : originCode (X.history.testedOrigin X.first) = originCode (Y.history.testedOrigin Y.first) :=
    (originCode_eq_of_nativeCast e hH hFirst).trans (transportHistory_originCode _ (F₂.relevel p) (F₂.ranks p) _)
  have h₂ : originCode (X.history.testedOrigin X.second) = originCode (Y.history.testedOrigin Y.second) :=
    (originCode_eq_of_nativeCast e hH hSecond).trans (transportHistory_originCode _ (F₂.relevel p) (F₂.ranks p) _)
  refine ⟨?_,?_⟩
  · rw [← classSevenNativeMask_code key, h₁, h₂, classSevenNativeMask_code]
  · have hOrigin : originCode (X.history.testedOrigin (if key.originalFirst then X.second else X.first)) =
        originCode (Y.history.testedOrigin (if key.originalFirst then Y.second else Y.first)) := by
      cases h : key.originalFirst
      · simpa only [h,Bool.false_eq_true,ite_false] using h₁
      · simpa only [h,ite_true] using h₂
    change nativeClassOriginNameV1 (X.history.testedOrigin (if key.originalFirst then X.second else X.first)) =
      nativeClassOriginNameV1 (Y.history.testedOrigin (if key.originalFirst then Y.second else Y.first))
    simpa only [originName_code] using congrArg nativeClassOriginNameV1 hOrigin

end SKUpper.Route
