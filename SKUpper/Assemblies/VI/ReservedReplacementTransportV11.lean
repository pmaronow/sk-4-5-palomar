module

public import SKUpper.Assemblies.VI.ReservedClassTermTransportV6
import all SKUpper.Assemblies.VI.ReservedClassTermTransportV6

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativePaper
namespace SKUpper

private def reservedSummandPairReadV11 {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (first : Bool) (part : OverlapPart) (y : ObservedTreeSample D.N X.arity 3) : ℝ :=
  physicalPairPart D X.history.original (if first then X.first else X.second)
    y.1 y.2.1 (y.2.2 (if first then 1 else 2)) part

private theorem measurable_reservedSummandPairReadV11 {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (first : Bool) (part : OverlapPart) : Measurable (reservedSummandPairReadV11 (D := D) X first part) := by
  let ab := if first then X.first else X.second
  let j : Fin 3 := if first then 1 else 2
  let Ω := ObservedTreeSample D.N X.arity 3
  have hread : Measurable (fun y : Ω => (y.1,y.2.2 j)) :=
    measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd.snd)
  have hself := (ReservedClassTermRelabelV6.measurable_enteringSelfV6 D (pairMeet X.history.original ab)).comp hread
  have hoverlap : Measurable (fun y : Ω => overlap D.N (y.2.1 ab.1) (y.2.1 ab.2)) :=
    (measurable_of_finite (fun σ : Fin X.arity → Configuration D.N =>
      overlap D.N (σ ab.1) (σ ab.2))).comp measurable_snd.fst
  cases part
  · exact hself.sub_const _
  · exact hoverlap.sub hself

private theorem reservedWholeSlot_eq_pairReadV11 {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (q : Level) (a : ℝ) (first : Bool) (y : ObservedTreeSample D.N X.arity 3) :
    reservedWholeSlot (D := D) a q X first y = reservedClip D q a
      (enteringSelf D q y.1 (y.2.2 0) - expectedSelfOverlap D q)
      (reservedSummandPairReadV11 X first .prefix y) := by
  cases first <;> rfl

private theorem measurable_reservedWholeSlotV11 {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (q : Level) (a : ℝ) (first : Bool) : Measurable (reservedWholeSlot (D := D) a q X first) := by
  let Ω := ObservedTreeSample D.N X.arity 3
  have hread : Measurable (fun y : Ω => (y.1,y.2.2 0)) :=
    measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd.snd)
  have hB := ((ReservedClassTermRelabelV6.measurable_enteringSelfV6 D q).comp hread).sub_const (expectedSelfOverlap D q)
  have hV := measurable_reservedSummandPairReadV11 (D := D) X first .prefix
  change Measurable (fun y => reservedWholeSlot (D := D) a q X first y)
  simp_rw [reservedWholeSlot_eq_pairReadV11, reservedClip, clip]
  have hWidth := (hB.abs.const_mul 2).add_const a
  exact ((measurable_const.max (measurable_const.min hB)).mul (hWidth.neg.max (hWidth.min hV))).sub
    (hV.const_mul _)

private theorem reservedReplacementPair_eq_readsV11 {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (q : Level) (a : ℝ) (first rawError : Bool) (part : OverlapPart)
    (y : ObservedTreeSample D.N X.arity 3) :
    reservedReplacementPair (D := D) q a X first part rawError y =
      (if rawError then protectedValue q X y.2.1 * reservedSummandPairReadV11 X first .prefix y -
          reservedWholeSlot a q X first y
        else reservedWholeSlot a q X first y - ∫ z, reservedWholeSlot a q X first z ∂physicalSummandLaw D X 2 3,
        reservedSummandPairReadV11 X (!first) part y) := by
  cases first <;> rfl

private theorem measurable_reservedReplacementPairV11 {D : Trial} {H : HistoryTree 4} (X : ConnectedSummand H)
    (q : Level) (a : ℝ) (first rawError : Bool) (part : OverlapPart) :
    Measurable (reservedReplacementPair (D := D) q a X first part rawError) := by
  change Measurable (fun y => reservedReplacementPair (D := D) q a X first part rawError y)
  simp_rw [reservedReplacementPair_eq_readsV11]
  have hClip := measurable_reservedWholeSlotV11 (D := D) X q a first
  have hFresh := measurable_reservedSummandPairReadV11 (D := D) X (!first) part
  have hOld := measurable_reservedSummandPairReadV11 (D := D) X first .prefix
  have hP : Measurable (fun y : ObservedTreeSample D.N X.arity 3 => protectedValue q X y.2.1) :=
    (measurable_of_finite (protectedValue (D := D) q X)).comp measurable_snd.fst
  cases rawError
  · exact (hClip.sub_const _).prodMk hFresh
  · exact ((hP.mul hOld).sub hClip).prodMk hFresh

namespace ReservedClassTermRelabelV6

variable {D : Trial} {strict : Bool} {c : Fin 13} {H J : HistoryTree 4}
  {X : ConnectedSummand H} {Y : ConnectedSummand J} (R : ReservedClassTermRelabelV6 D strict c X Y)

private theorem pairRead_eqV11 (first : Bool) (part : OverlapPart)
    (y : ObservedTreeSample D.N Y.arity 3) :
    reservedSummandPairReadV11 (D := D) X first part (reservedObservedRelabelV6 R.spin y) =
      reservedSummandPairReadV11 (D := D) Y first part y := by
  have firstMeet : pairMeet X.history.original X.first = pairMeet Y.history.original Y.first := by
    rw [← R.first]
    exact R.meets X.first.1 X.first.2
  have secondMeet : pairMeet X.history.original X.second = pairMeet Y.history.original Y.second := by
    rw [← R.second]
    exact R.meets X.second.1 X.second.2
  have f₁ : R.spin X.first.1 = Y.first.1 := congrArg Prod.fst R.first
  have f₂ : R.spin X.first.2 = Y.first.2 := congrArg Prod.snd R.first
  have s₁ : R.spin X.second.1 = Y.second.1 := congrArg Prod.fst R.second
  have s₂ : R.spin X.second.2 = Y.second.2 := congrArg Prod.snd R.second
  cases first <;> cases part <;>
    simp [reservedSummandPairReadV11, physicalPairPart, reservedObservedRelabelV6,
      firstMeet, secondMeet, f₁, f₂, s₁, s₂]

private theorem wholeSlot_eqV11 (q : Level) (a : ℝ) (first : Bool) (y : ObservedTreeSample D.N Y.arity 3) :
    reservedWholeSlot (D := D) a q X first (reservedObservedRelabelV6 R.spin y) =
      reservedWholeSlot (D := D) a q Y first y := by
  rw [reservedWholeSlot_eq_pairReadV11, reservedWholeSlot_eq_pairReadV11, R.pairRead_eqV11]
  rfl

include R in
private theorem wholeCenter_eqV11 (q : Level) (a : ℝ) (first : Bool) :
    (∫ y, reservedWholeSlot (D := D) a q X first y ∂physicalSummandLaw D X 2 3) =
      ∫ y, reservedWholeSlot (D := D) a q Y first y ∂physicalSummandLaw D Y 2 3 := by
  rw [← R.physical, integral_map (measurable_reservedObservedRelabelV6 R.spin).aemeasurable
    (measurable_reservedWholeSlotV11 (D := D) X q a first).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall (R.wholeSlot_eqV11 q a first))

include R in

theorem reservedReplacementMoment_eqV11 (q : Level) (a : ℝ) (first rawError : Bool) (part : OverlapPart) :
    reservedReplacementMoment (D := D) q a X first part rawError =
      reservedReplacementMoment (D := D) q a Y first part rawError := by
  have hT := measurable_reservedReplacementPairV11 (D := D) X q a first rawError part
  have hProd : Measurable (fun y : ObservedTreeSample D.N X.arity 3 =>
      (reservedReplacementPair q a X first part rawError y).1 *
        (reservedReplacementPair q a X first part rawError y).2) :=
    hT.fst.mul hT.snd
  change (∫ y, (reservedReplacementPair q a X first part rawError y).1 *
      (reservedReplacementPair q a X first part rawError y).2 ∂physicalSummandLaw D X 2 3) =
    ∫ y, (reservedReplacementPair q a Y first part rawError y).1 *
      (reservedReplacementPair q a Y first part rawError y).2 ∂physicalSummandLaw D Y 2 3
  rw [← R.physical, integral_map (measurable_reservedObservedRelabelV6 R.spin).aemeasurable
    hProd.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [reservedReplacementPair_eq_readsV11, R.pairRead_eqV11,
    R.wholeSlot_eqV11, R.wholeCenter_eqV11]
  simp only [protectedValue, reservedObservedRelabelV6, Function.comp_apply, R.original]

end ReservedClassTermRelabelV6
end SKUpper
