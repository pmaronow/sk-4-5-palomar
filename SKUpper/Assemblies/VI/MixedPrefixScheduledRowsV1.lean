module
public import SKUpper.Statements.II.VarianceMapTransport
public import SKUpper.Route.MixedExteriorScheduledPrice
public import SKUpper.Route.Marked.NativeScheduleExpansion
import all SKUpper.Route.MixedExteriorRows
import all SKUpper.Assemblies.III.SingleForkRawParityV4

@[expose] public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativePaper QuantitativeFollowup
open SKUpper.Marked
open SKUpper.Marked.NativeSchedule
open scoped Classical ENNReal BigOperators

namespace SKUpper.Route

open private sourcePrefactor_bound from SKUpper.Assemblies.III.SingleForkRawParityV4
open private mixedPayoff_abs_le from SKUpper.Route.MixedExteriorRows

public def scheduledPrefixRow {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (L : NativeSchedule.RowIndex choices singleForkFamily) (q : Level)
    (w : Fin (L.shapeKey.1.rankCount + L.shapeKey.2.rankCount) → ℝ) : ℝ :=
  if hq : q ∈ physicalInterior then
    L.payoff g (singleForkScheduledMixedReadout choices g .bothPrefixes)
      (shapePoint (⟨q, hq⟩ : SingleForkExterior) L.shapeKey.1 L.shapeKey.2 w)
  else 0

public theorem scheduledPrefixRow_eq_signedMoment {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (L : NativeSchedule.RowIndex choices singleForkFamily)
    {q : Level} (hq : q ∈ physicalInterior)
    (w : Fin (L.shapeKey.1.rankCount + L.shapeKey.2.rankCount) → ℝ) :
    let z := shapePoint (⟨q,hq⟩ : SingleForkExterior) L.shapeKey.1 L.shapeKey.2 w
    let R := L.row g
    let A := (singleForkScheduledChoice choices g z.1.1).val
    let u := R.firstMove z.1.1 z.1.2
    let v := R.secondMove z.1.1 z.1.2 z.2
    let X := A.summand u v
    scheduledPrefixRow g L q w = if z ∈ R.occupied then
      if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X then 0 else
        (u.coefficient D A.base.skeleton * v.coefficient D (u.apply A.first).after.skeleton *
          scalarSourceCumulant D X 0 1) * singleForkPartMomentV4 D X .bothPrefixes
    else 0 := by
  intro z R A u v X
  rw [scheduledPrefixRow, dite_eq_left hq]
  change R.occupied.indicator (fun _ =>
    (u.coefficient D A.base.skeleton * v.coefficient D (u.apply A.first).after.skeleton) *
      singleForkMixedPartTestV4 A q .bothPrefixes u v) z = _
  by_cases hOcc : z ∈ R.occupied
  · rw [indicator_of_mem hOcc, ite_eq_left hOcc]
    change _ * (if singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X then 0 else _) = _
    by_cases hMask : singleForkDrawnV4 X = true ∨ singleForkTaggedV4 q X
    · simp only [ite_eq_left hMask, mul_zero]
    · simp only [ite_eq_right hMask, mul_assoc]
      rfl
  · rw [indicator_of_notMem hOcc, ite_eq_right hOcc]

public theorem measurable_scheduledPrefixRow {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (L : NativeSchedule.RowIndex choices singleForkFamily)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D) :
    Measurable (Function.uncurry (scheduledPrefixRow g L)) := by
  let Rank := Fin (L.shapeKey.1.rankCount + L.shapeKey.2.rankCount) → ℝ
  let region : Set (Level × Rank) := {z | z.1 ∈ physicalInterior}
  have hInterior : MeasurableSet physicalInterior :=
    measurable_subtype_coe (measurableSet_Ioo : MeasurableSet (Ioo (0 : ℝ) 1))
  have hRegion : MeasurableSet region := measurable_fst hInterior
  have hClock : Measurable (fun z : region => (⟨z.val.1, z.property⟩ : SingleForkExterior)) :=
    measurable_subtype_coe.fst.subtype_mk
  have hRank := (shapePair_preserving D L.shapeKey.1 L.shapeKey.2).measurable.comp
    (measurable_subtype_coe.snd : Measurable (fun z : region => z.val.2))
  have hShape : Measurable (fun z : region =>
      shapePoint (⟨z.val.1, z.property⟩ : SingleForkExterior) L.shapeKey.1 L.shapeKey.2 z.val.2) := by
    simp_rw [shapePoint_eq_pair]
    exact (hClock.prodMk hRank.fst).prodMk hRank.snd
  have hNative := L.measurable_payoff g _
    (measurable_singleForkScheduledMixedReadout L g .bothPrefixes clock mass)
  exact (hNative.comp hShape).dite measurable_const hRegion

public theorem scheduledPrefixRow_abs_le {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (L : NativeSchedule.RowIndex choices singleForkFamily)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (q : Level) (w : Fin (L.shapeKey.1.rankCount + L.shapeKey.2.rankCount) → ℝ) :
    |scheduledPrefixRow g L q w| ≤ 3072 := by
  unfold scheduledPrefixRow
  split
  · exact mixedPayoff_abs_le L g .bothPrefixes clock mass _
  · norm_num

public theorem scheduledPrefixRow_integrable {D : Trial} {choices : SourceChoices D}
    (g : AllGeometry choices) (L : NativeSchedule.RowIndex choices singleForkFamily)
    (clock : VarianceClockGeometry D) (mass : VarianceClockMassTransport D)
    (J : Set Level) (a : Level → ℝ) (ha : Measurable a) (hb : ∀ q, |a q| ≤ 1) :
    Integrable (fun p => a p.1 * scheduledPrefixRow g L p.1 p.2)
      (((freeMeasure D).restrict J).prod
        (reservedRankLawV4 D (L.shapeKey.1.rankCount + L.shapeKey.2.rankCount))) := by
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ := freeRanks_finite D
  apply Integrable.of_bound ((ha.comp measurable_fst).mul
    (measurable_scheduledPrefixRow g L clock mass)).aestronglyMeasurable 3072
  exact .of_forall fun p => by
    change ‖a p.1 * scheduledPrefixRow g L p.1 p.2‖ ≤ 3072
    rw [Real.norm_eq_abs, abs_mul]
    simpa only [one_mul] using mul_le_mul (hb p.1)
      (scheduledPrefixRow_abs_le g L clock mass p.1 p.2) (abs_nonneg _) zero_le_one

set_option maxHeartbeats 950000 in

public theorem scheduledPrefixIntegral_eq_sum_rows {D : Trial} (K : Constants D.β)
    (tag : TrialClass) (hD : SectionFive D K tag) (transport : VarianceMapTransportStatement)
    (htag : tag ≠ .ordinary) (J : Set Level) (hJ : MeasurableSet J) (hInterior : J ⊆ physicalInterior)
    (a : Level → ℝ) (ha : Measurable a) (hb : ∀ q, |a q| ≤ 1) :
    let domain : sourceTestDomain D K tag := ⟨hD.1, hD.2.1, hD⟩
    let choices := selectedChoices K tag domain
    let g := selectedGeometry K tag domain
    let _ := Fintype.ofFinite (NativeSchedule.RowIndex choices singleForkFamily)
    (∫ q, a q * selectedSingleForkMixedPartExterior K tag hD .bothPrefixes q
      ∂(freeMeasure D).restrict J) =
      sourcePrefactor D false * ∑ L : NativeSchedule.RowIndex choices singleForkFamily,
        ∫ w, ∫ q, a q * scheduledPrefixRow g L q w ∂(freeMeasure D).restrict J
          ∂reservedRankLawV4 D (L.shapeKey.1.rankCount + L.shapeKey.2.rankCount) := by
  intro domain choices g _
  obtain ⟨clock, mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact transport D K .hard hD
    | middle => exact transport D K .middle hD
  let η := (freeMeasure D).restrict J
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let _ := freeRanks_finite D
  let f := singleForkScheduledMixedReadout choices g .bothPrefixes
  let rows := NativeSchedule.RowIndex choices singleForkFamily
  let ν (L : rows) := reservedRankLawV4 D (L.shapeKey.1.rankCount + L.shapeKey.2.rankCount)
  let term (L : rows) (q : Level) := ∫ w, a q * scheduledPrefixRow g L q w ∂ν L
  have hμ (L : rows) : IsFiniteMeasure (ν L) := by dsimp [ν, reservedRankLawV4]; infer_instance
  have hInt (L : rows) : Integrable (fun p : Level × _ =>
      a p.1 * scheduledPrefixRow g L p.1 p.2) (η.prod (ν L)) :=
    scheduledPrefixRow_integrable g L clock mass J a ha hb
  have hEach (q : Level) (hq : q ∈ physicalInterior) (L : rows) :
      (∫ w, scheduledPrefixRow g L q w ∂ν L) = L.integral g f ⟨q, hq⟩ := by
    simp only [scheduledPrefixRow, dite_eq_left hq, ν]
    exact L.integral_shapePayoff g f
      (L.measurable_payoff g f (measurable_singleForkScheduledMixedReadout L g .bothPrefixes clock mass))
      ⟨3072, mixedPayoff_abs_le L g .bothPrefixes clock mass⟩ ⟨q, hq⟩ _ _ (Prod.eta _).symm
  calc
    _ = ∫ q, sourcePrefactor D false * (∑ L : rows, term L q) ∂η := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := freeMeasure D) hJ] with q hq
      have hq' := hInterior hq
      let x : SingleForkExterior := ⟨q, hq'⟩
      unfold selectedSingleForkMixedPartExterior
      rw [dite_eq_left hq']
      change a q * (sourcePrefactor D false *
        ScheduledMoveRows.nativeValue (NativeSchedule.pipeline choices g singleForkFamily) f x) = _
      rw [nativeValue_eq_sum_rows g singleForkFamily f
        (fun L => L.measurable_payoff g f
          (measurable_singleForkScheduledMixedReadout L g .bothPrefixes clock mass))
        (fun L => ⟨3072, mixedPayoff_abs_le L g .bothPrefixes clock mass⟩) x]
      simp_rw [term, integral_const_mul, hEach q hq']
      rw [← Finset.mul_sum]
      ring
    _ = sourcePrefactor D false * ∑ L : rows, ∫ q, term L q ∂η := by
      rw [integral_const_mul, integral_finsetSum _]
      intro L _
      let _ := hμ L
      exact (hInt L).integral_prod_left
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro L _
      let _ := hμ L
      exact integral_integral_swap (hInt L)

public theorem scheduledPrefixIntegral_abs_le_mass {D : Trial} (K : Constants D.β)
    (tag : TrialClass) (hD : SectionFive D K tag) (transport : VarianceMapTransportStatement)
    (htag : tag ≠ .ordinary) (J : Set Level) (hJ : MeasurableSet J) (hInterior : J ⊆ physicalInterior)
    (a : Level → ℝ) (hb : ∀ q, |a q| ≤ 1) :
    |∫ q, a q * selectedSingleForkMixedPartExterior K tag hD .bothPrefixes q
      ∂(freeMeasure D).restrict J| ≤ (D.β ^ 4 / 8) * (21 * (73 * 48)) * (freeMeasure D).real J := by
  obtain ⟨clock, mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact transport D K .hard hD
    | middle => exact transport D K .middle hD
  have domain : sourceTestDomain D K tag := ⟨hD.1, hD.2.1, hD⟩
  obtain ⟨choices, realized⟩ := chooseRealizedSource sourceRealizationV2 K tag domain
  let S : SingleForkRealizedSourceV4 D := ⟨choices, realized⟩
  let η := (freeMeasure D).restrict J
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let B := (D.β ^ 4 / 8) * (21 * (73 * 48))
  rw [integral_selectedSingleForkMixedPartExterior_eq_realized clock mass K tag hD S
    .bothPrefixes J hJ hInterior a, ← Real.norm_eq_abs]
  calc
    ‖∫ q, a q * S.mixedPart .bothPrefixes q ∂η‖ ≤ ∫ _q, B ∂η := by
      apply norm_integral_le_of_norm_le (integrable_const B)
      exact .of_forall fun q => by
        rw [Real.norm_eq_abs, abs_mul]
        have hPart := (abs_singleForkRealizedMixedPart_le clock mass S .bothPrefixes q).trans
          (mul_le_mul_of_nonneg_right (sourcePrefactor_bound D) (by norm_num))
        simpa only [one_mul] using mul_le_mul (hb q) hPart (abs_nonneg _) zero_le_one
    _ = _ := by
      rw [integral_const, smul_eq_mul, measureReal_restrict_apply_univ, mul_comm]

end SKUpper.Route
