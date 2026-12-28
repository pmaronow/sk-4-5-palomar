module
public import SKUpper.Assemblies.VI.MixedPrefixScalarRankMomentV1
public import SKUpper.Route.MixedExteriorScheduledPrice
import all SKUpper.Assemblies.VI.ReservedSelectedNativeMeetBorelV1
import all SKUpper.Assemblies.VI.ReservedSelectedNativeCoefficientBorelV1
import all SKUpper.Assemblies.VI.ReservedCanonicalThermalContactsV1
import all SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6
import all SKUpper.Marked.NativeMoveSchedule

@[expose] public section
noncomputable section
open Set FourPapersCommon
open scoped Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

namespace SKUpper.Route
open Marked.NativeSchedule

open private pairMeet_from_output_cast from SKUpper.Assemblies.VI.ReservedSelectedNativeMeetBorelV1
open private original_cast_eq from SKUpper.Assemblies.VI.ReservedSelectedNativeCoefficientBorelV1
open private pairMeet_keepAppend from SKUpper.Assemblies.VI.ReservedCanonicalThermalContactsV1
open private originCode transportHistory_originCode from SKUpper.Assemblies.VI.ReservedScheduleGeometryProofV6

private theorem testedOrigin_from_output_cast {k l : ℕ} (e : k = l)
    {G : HistoryTree k} {H : HistoryTree l} (hG : cast (congrArg HistoryTree e) G = H)
    {a : Fin k × Fin k} {b : Fin l × Fin l} (hPair : (Fin.cast e a.1,Fin.cast e a.2) = b) :
    G.testedOrigin a = H.testedOrigin b := by
  subst l
  have h : a = b := by simpa only [Fin.cast_refl,id_eq,Prod.mk.eta] using hPair
  rw [h,show G = H from hG]

theorem mixedPrefixNative_originalMeet {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily)
    (z : (SingleForkExterior × (ℝ × ℝ)) × (ℝ × ℝ)) :
    let X := nativeRowActualSummand J g z
    pairMeet X.history.original (X.original 0,X.original 1) = z.1.1.val := by
  let M := scheduledRowMovesV1 (J.row g) z
  let A := M.first
  let B := M.second
  have hSeed : pairMeet M.base.original (0,1) = z.1.1.val := by
    obtain ⟨_,hOrig⟩ := singleFork_original z.1.1
    change pairMeet (singleForkFamily.history z.1.1).original (0,1) = _
    rw [hOrig]
    rfl
  exact (pairMeet_keepAppend B (A.keep.spin 0) (A.keep.spin 1)).trans
    ((pairMeet_keepAppend A 0 1).trans hSeed)

private theorem originCode_isDrawn (o : TestedOrigin) : isDrawn (originCode o) = isDrawn o := by
  cases o <;> rfl

private def originalRole (o : TestedOrigin) : Prop := o = .earlier ∨ o = .later

private theorem originCode_originalRole (o : TestedOrigin) : originalRole (originCode o) ↔ originalRole o := by
  cases o <;> simp [originCode,originalRole]

theorem mixedPrefixNative_masks_eq_template {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (J : RowIndex choices singleForkFamily) (z : J.occupied) :
    let X := nativeRowActualSummand J g z.val
    let T := nativeRowTemplateScalarSummand J z.val.1.1
    (singleForkDrawnV4 X = singleForkDrawnV4 T) ∧
    (singleForkTaggedV4 z.val.1.1.val X ↔
      singleForkTaggedV4 (pairMeet T.history.original (T.original 0,T.original 1)) T) := by
  intro X T
  let p := J.lift z
  let H := J.secondCell.output.history p
  obtain ⟨e,hH,hO,hF,hS⟩ := nativeRowActualSummand_history J g z
  change cast (congrArg HistoryTree e) X.history = H at hH
  change Fin.cast e ∘ X.original = T.original at hO
  change (Fin.cast e X.first.1,Fin.cast e X.first.2) = T.first at hF
  change (Fin.cast e X.second.1,Fin.cast e X.second.2) = T.second at hS
  have hG : cast (congrArg OriginalTree e) X.history.original = H.original :=
    (original_cast_eq e X.history).symm.trans (congrArg HistoryTree.original hH)
  have hMeet (a : Fin X.arity × Fin X.arity) (b : Fin T.arity × Fin T.arity)
      (ha : (Fin.cast e a.1,Fin.cast e a.2) = b) :
      pairMeet X.history.original a = J.secondCell.relevel p (pairMeet T.history.original b) :=
    pairMeet_from_output_cast e hG ha
  have hOrigin (a : Fin X.arity × Fin X.arity) (b : Fin T.arity × Fin T.arity)
      (ha : (Fin.cast e a.1,Fin.cast e a.2) = b) :
      originCode (X.history.testedOrigin a) = originCode (T.history.testedOrigin b) := by
    rw [testedOrigin_from_output_cast e hH ha]
    exact transportHistory_originCode J.secondCell.template.after (J.secondCell.relevel p)
      (J.secondCell.output.ranks p) b
  have qEq : z.val.1.1.val =
      J.secondCell.relevel p (pairMeet T.history.original (T.original 0,T.original 1)) :=
    (mixedPrefixNative_originalMeet g J z.val).symm.trans
      (hMeet _ _ (Prod.ext (congrFun hO 0) (congrFun hO 1)))
  have hTag (a : Fin X.arity × Fin X.arity) (b : Fin T.arity × Fin T.arity)
      (ha : (Fin.cast e a.1,Fin.cast e a.2) = b) :
      atOriginalTag X.history a z.val.1.1.val ↔
        atOriginalTag T.history b (pairMeet T.history.original (T.original 0,T.original 1)) := by
    change (_ = _ ∧ originalRole (X.history.testedOrigin a)) ↔
      (_ = _ ∧ originalRole (T.history.testedOrigin b))
    refine and_congr ?_ ?_
    · rw [hMeet a b ha,qEq]
      exact (J.secondCell.relevel p).injective.eq_iff
    · rw [← originCode_originalRole (X.history.testedOrigin a), hOrigin a b ha,
        originCode_originalRole]
  have hDraw (a : Fin X.arity × Fin X.arity) (b : Fin T.arity × Fin T.arity)
      (ha : (Fin.cast e a.1,Fin.cast e a.2) = b) :
      isDrawn (X.history.testedOrigin a) = isDrawn (T.history.testedOrigin b) := by
    simpa only [originCode_isDrawn] using congrArg isDrawn (hOrigin a b ha)
  exact ⟨by simp only [singleForkDrawnV4,hDraw _ _ hF,hDraw _ _ hS],
    and_congr (hTag _ _ hF) (hTag _ _ hS)⟩

end SKUpper.Route
