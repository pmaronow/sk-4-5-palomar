module
public import UQuadraticTape
public import UPhysicalRoot
public import SKUpper.Route.MixedExteriorIntegrability
import all SKUpper.Route.MixedRankSections
import all SKUpper.Assemblies.III.SingleForkMixedPartsV4
import Batteries.Tactic.OpenPrivate

@[expose] public section

open Set MeasureTheory Filter SKUpper SKUpper.Route
open scoped Classical BigOperators ENNReal

namespace SKSharp
noncomputable section

open Marked.NativeSchedule (SingleForkExterior)
open private mixedRankValue_integrable from SKUpper.Route.MixedRankSections
open private connectedIntegral_sum_of_sections drawn_eq_false_of_tagged partMoment_sum
  from SKUpper.Assemblies.III.SingleForkMixedPartsV4

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

theorem actualMixed_eq_add_parts {D : Trial}
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (S : SingleForkRealizedSourceV4 D) (q : Level) :
    S.mixed q = S.mixedPart .bothPrefixes q + S.mixedPart .oneThermal q +
      S.mixedPart .bothThermal q := by
  let A := S.appends q
  let R := Marked.singleForkRealizedAppendsV4 q S.choices S.realized
  have hFresh := mixedRankValue_integrable R clock mass .fresh
  have hOriginal := mixedRankValue_integrable R clock mass .original
  have hParts (p : SingleForkMixedPartV4) := mixedRankValue_integrable R clock mass (.part p)
  let f (u : A.FirstChoice) (v : A.SecondChoice u) := singleForkRawTestV4 (D := D) (A.summand u v)
  let tests (i : Fin 5) : (u : A.FirstChoice) → A.SecondChoice u → ℝ :=
    ![singleForkFreshRankedTestV4 A, singleForkOriginalRankedTestV4 A q,
      singleForkMixedPartTestV4 A q .bothPrefixes, singleForkMixedPartTestV4 A q .oneThermal,
      singleForkMixedPartTestV4 A q .bothThermal] i
  have htest (i : Fin 5) : singleForkRankedIntegrableV4 A (tests i) := by
    fin_cases i
    · exact hFresh
    · exact hOriginal
    · exact hParts .bothPrefixes
    · exact hParts .oneThermal
    · exact hParts .bothThermal
  have hsum := connectedIntegral_sum_of_sections A htest (f := f) (fun u v => by
    let X := A.summand u v
    change singleForkRawTestV4 (D := D) X = _
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, tests, Matrix.cons_val_zero,
      Matrix.cons_val_succ, singleForkFreshRankedTestV4, singleForkOriginalRankedTestV4,
      singleForkMixedPartTestV4, show A.summand u v = X from rfl]
    by_cases ho : singleForkTaggedV4 q X
    · simp [ho, drawn_eq_false_of_tagged X ho]
    by_cases hd : singleForkDrawnV4 X = true
    · simp [ho, hd]
    simp [ho, hd, singleForkRawTestV4, partMoment_sum]
    ring)
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero, tests, Matrix.cons_val_zero,
      Matrix.cons_val_succ] at hsum
  unfold SingleForkRealizedSourceV4.mixed SingleForkRealizedSourceV4.full
    SingleForkRealizedSourceV4.bothFresh SingleForkRealizedSourceV4.bothOriginal
    SingleForkRealizedSourceV4.mixedPart
  dsimp only
  change sourcePrefactor D false * A.integral f - sourcePrefactor D false *
    A.integral (singleForkFreshRankedTestV4 A) - sourcePrefactor D false *
    A.integral (singleForkOriginalRankedTestV4 A q) = _
  rw [hsum]
  ring

def actualMixedMaskedTest {D : Trial} (A : ConnectedAppends D 2) (q : Level)
    (u : A.FirstChoice) (v : A.SecondChoice u) : ℝ :=
  let X := A.summand u v
  if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X then 0 else singleForkRawTestV4 (D := D) X

theorem actualMixed_eq_mask {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (S : SingleForkRealizedSourceV4 D) (q : Level) :
    S.mixed q = sourcePrefactor D false * (S.appends q).integral (actualMixedMaskedTest (S.appends q) q) := by
  let A := S.appends q
  let R := Marked.singleForkRealizedAppendsV4 q S.choices S.realized
  let parts : Fin 3 → SingleForkMixedPartV4 := ![.bothPrefixes,.oneThermal,.bothThermal]
  let F (i : Fin 3) := singleForkMixedPartTestV4 A q (parts i)
  have e₀ : parts 0 = .bothPrefixes := rfl
  have e₁ : parts 1 = .oneThermal := rfl
  have e₂ : parts 2 = .bothThermal := rfl
  have htest (i : Fin 3) : singleForkRankedIntegrableV4 A (F i) :=
    mixedRankValue_integrable R clock mass (.part (parts i))
  have h := connectedIntegral_sum_of_sections A htest (f := actualMixedMaskedTest A q) (by
    intro u v
    let X := A.summand u v
    simp only [Fin.sum_univ_three,F,e₀,e₁,e₂,
      actualMixedMaskedTest,singleForkMixedPartTestV4,show A.summand u v = X from rfl]
    by_cases h : singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X
    · simp only [ite_eq_left h,add_zero]
    · simp only [ite_eq_right h,singleForkRawTestV4,partMoment_sum]
      ring)
  simp only [Fin.sum_univ_three,F,e₀,e₁,e₂] at h
  rw [actualMixed_eq_add_parts clock mass S q,h]
  unfold SingleForkRealizedSourceV4.mixedPart
  ring

theorem actualMixed_measurable {D : Trial} (clock : VarianceClockGeometry D)
    (mass : VarianceClockMassTransport D) (S : SingleForkRealizedSourceV4 D) :
    AEStronglyMeasurable S.mixed ((freeMeasure D).restrict physicalInterior) := by
  let g : Marked.NativeSchedule.AllGeometry S.choices := fun k H =>
    (S.realized k H (Marked.NativeSchedule.history_arity_pos H)).1
  have hm (part : SingleForkMixedPartV4) : Measurable (fun q : SingleForkExterior => S.mixedPart part q.val) := by
    let f := singleForkScheduledMixedReadout S.choices g part
    have he : (fun q : SingleForkExterior => S.mixedPart part q.val) =
        fun q => sourcePrefactor D false *
          ScheduledMoveRows.nativeValue (Marked.NativeSchedule.singleForkAppends S.choices g) f q :=
      funext fun q => (singleForkScheduledMixed_eq_realized clock mass S S.choices g part q).symm
    rw [he]
    exact (singleForkScheduledMixed_support g part clock mass).measurableNative.const_mul _
  have hm' : Measurable (fun q : SingleForkExterior => S.mixed q.val) := by
    simp_rw [actualMixed_eq_add_parts clock mass S]
    exact ((hm .bothPrefixes).add (hm .oneThermal)).add (hm .bothThermal)
  let F (q : Level) := if q ∈ physicalInterior then S.mixed q else 0
  have hI : MeasurableSet physicalInterior :=
    measurable_subtype_coe (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
  have hMeas : Measurable F := by
    apply measurable_of_restrict_of_restrict_compl hI
    · change Measurable (fun q : SingleForkExterior => F q.val)
      have h : (fun q : SingleForkExterior => F q.val) = fun q => S.mixed q.val :=
        funext fun q => ite_eq_left q.property
      rw [h]
      exact hm'
    · change Measurable (fun q : (physicalInteriorᶜ : Set Level) => F q.val)
      have h : (fun q : (physicalInteriorᶜ : Set Level) => F q.val) = 0 :=
        funext fun q => ite_eq_right q.property
      rw [h]
      exact measurable_const
  refine hMeas.aestronglyMeasurable.congr ?_
  filter_upwards [ae_restrict_mem (μ := freeMeasure D) hI] with q hq
  exact ite_eq_left hq

end
end SKSharp
