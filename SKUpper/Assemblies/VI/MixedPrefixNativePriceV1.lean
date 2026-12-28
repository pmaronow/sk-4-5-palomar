module
public import SKUpper.Assemblies.VI.MixedPrefixAllPaidBandsV1
public import SKUpper.Assemblies.VI.MixedPrefixScheduledRosterPriceV1
public import SKUpper.Assemblies.VI.MixedPrefixSignedPhysicalSectionV1
import all SKUpper.Assemblies.VI.ReservedSelectedPayingSlotV1
import all SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal BigOperators
namespace SKUpper.Route
open Marked.NativeSchedule

open private splitPayingSlot uniquePayingSlot from SKUpper.Assemblies.VI.ReservedSelectedPayingSlotV1
open private reservedRankFinite reservedRankMass_le_one from SKUpper.Assemblies.VI.ReservedReceiverCoverOccurrenceV4

private abbrev OtherPrefixRanks {c : ℕ} (slot : Fin c) := {i : Fin c // i ≠ slot} → ℝ

private theorem prefixRankJoin_preserving (D : Trial) {c : ℕ} (slot : Fin c) :
    MeasurePreserving (splitPayingSlot slot).symm
      ((Measure.pi fun _ : {j : Fin c // j ≠ slot} => freeRanks D.s).prod (freeRanks D.s))
      (reservedRankLawV4 D c) := by
  let μ := freeRanks D.s
  let _ : IsFiniteMeasure μ := reservedRankFinite D
  have hs : MeasurePreserving (splitPayingSlot slot)
      (Measure.pi fun _ : Fin c => μ)
      ((Measure.pi fun _ : {j : Fin c // j ≠ slot} => μ).prod μ) :=
    ((MeasurePreserving.id _).prod (measurePreserving_piUnique
      (fun _ : {j : Fin c // ¬j ≠ slot} => μ))).comp
        (measurePreserving_piEquivPiSubtypeProd (fun _ : Fin c => μ) (· ≠ slot))
  exact hs.symm _

private theorem prefixRankJoin_update {c : ℕ} (slot : Fin c) (v : OtherPrefixRanks slot) (w : ℝ) :
    (splitPayingSlot slot).symm (v,w) =
      Function.update ((splitPayingSlot slot).symm (v,0)) slot w := by
  ext j
  by_cases h : j = slot
  · subst j
    calc
      _ = w := selectedPayingJoin_rank slot (((0,0),v),w)
      _ = _ := by simp only [Function.update_self]
  · rw [Function.update_of_ne h]
    exact (selectedPayingJoin_other slot (((0,0),v),w) ⟨j,h⟩).trans
      (selectedPayingJoin_other slot (((0,0),v),0) ⟨j,h⟩).symm

private theorem prefixUnpaidRankMass {c : ℕ} (D : Trial) (slot : Fin c) :
    ((Measure.pi fun _ : {j : Fin c // j ≠ slot} => freeRanks D.s)).real univ ≤ 1 := by
  let _ : IsFiniteMeasure (freeRanks D.s) := reservedRankFinite D
  have h : (Measure.pi fun _ : {j : Fin c // j ≠ slot} => freeRanks D.s) univ ≤ 1 := by
    rw [Measure.pi_univ]
    exact Finset.prod_le_one (fun _ _ => reservedRankMass_le_one D)
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa only [ENNReal.ofReal_one] using h)

set_option maxHeartbeats 1900000 in

theorem mixedPrefixScheduledRowPrice_of_pinsV1
    (transport : VarianceMapTransportStatement) (pins : SingleProjectionRanksStatement) :
    MixedPrefixScheduledRowPriceV1Statement := by
  intro β hβ
  obtain ⟨A,p,hA,hp,price⟩ := mixedPrefixFixedLawAllBandsPriceV1 pins β hβ
  refine ⟨A*31488,p,by positivity,hp,2,?_⟩
  intro D K tag hβD hN htag hD i J hJ hBand a ha hAmp dom choices g L _
  obtain ⟨clock,mass⟩ : VarianceClockGeometry D ∧ VarianceClockMassTransport D := by
    cases tag with
    | ordinary => exact (htag rfl).elim
    | hard => exact transport D K .hard hD
    | middle => exact transport D K .middle hD
  have hρ : 0 < D.ρ := clock.1.1
  have hL : 0 ≤ logSize D.N := by
    unfold logSize
    linarith [Real.log_nonneg (show (1:ℝ) ≤ 2+D.N by linarith [Nat.cast_nonneg (α := ℝ) D.N])]
  let priceScale := A * logSize D.N ^ p / clockMass D.N D.β D.ρ * 31488
  have hScale : 0 ≤ priceScale := by
    dsimp [priceScale]
    unfold clockMass fieldSpeed
    positivity
  have eqScale : A*31488 * logSize D.N ^ p / clockMass D.N D.β D.ρ = priceScale :=
    by dsimp [priceScale]; ring
  rw [eqScale]
  rcases mixedPrefixNativeFixedClockGeometryV1 g L with empty | ⟨b,slot,earlier,ne,geometry⟩
  · have hEmpty (q : Level) (t : MixedPrefixRankSlotV1 L → ℝ) :
        scheduledPrefixRow g L q t = 0 := by
      by_contra h
      obtain ⟨hq,hLive⟩ := mixedPrefixClockPayoff_liveV1 g L q t h
      exact empty _ _ hLive
    simpa only [hEmpty,mul_zero,integral_zero,abs_zero] using hScale
  · let c := L.shapeKey.1.rankCount + L.shapeKey.2.rankCount
    let μ := (freeMeasure D).restrict J
    let η := (freeMeasure D).restrict (cdfBand D i)
    let ν := freeRanks D.s
    let ν₀ := Measure.pi (fun _ : {j : Fin c // j ≠ slot} => ν)
    let f := J.indicator a
    have hf : Measurable f := ha.indicator hJ
    have hfBound (q : Level) : |f q| ≤ 1 := by
      by_cases hq : q ∈ J
      · exact (congrArg abs (indicator_of_mem hq a)).trans_le (hAmp q)
      · simp [f, hq]
    let _ : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
    let _ : IsFiniteMeasure ν := reservedRankFinite D
    have hpay : ∀ v : OtherPrefixRanks slot,
        |∫ w, ∫ q, a q * scheduledPrefixRow g L q ((splitPayingSlot slot).symm (v,w)) ∂μ ∂ν| ≤
          priceScale := by
      intro v
      let other := (splitPayingSlot slot).symm (v,0)
      let integrand (z : Level × ℝ) :=
        a z.1 * scheduledPrefixRow g L z.1 (Function.update other slot z.2)
      have hUpdate : Measurable (fun w => Function.update other slot w) := by
        apply Measurable.of_eval
        intro j
        by_cases hj : j = slot
        · subst j
          simp only [Function.update_self]
          exact measurable_id
        · simp only [Function.update_of_ne hj]
          exact measurable_const
      have hLift : Measurable (fun z : Level × ℝ => (z.1, Function.update other slot z.2)) :=
        measurable_fst.prodMk (hUpdate.comp measurable_snd)
      have hRow : Measurable (fun z : Level × ℝ =>
          scheduledPrefixRow g L z.1 (Function.update other slot z.2)) :=
        (measurable_scheduledPrefixRow g L clock mass).comp hLift
      have hI : Integrable integrand (μ.prod ν) := by
        apply Integrable.of_bound ((ha.comp measurable_fst).mul hRow).aestronglyMeasurable 3072
        exact .of_forall fun z => by
          change ‖a z.1 * scheduledPrefixRow g L z.1 (Function.update other slot z.2)‖ ≤ 3072
          rw [Real.norm_eq_abs,abs_mul]
          exact (mul_le_mul (hAmp _) (scheduledPrefixRow_abs_le g L clock mass _ _)
            (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      obtain ⟨Ω,P,original,fresh,hmO,hO,hmF,hF,hExact⟩ :=
        mixedPrefixSignedPhysicalSectionV1 dom g L b slot earlier ne geometry other
      have hBound := price D K tag hβD.symm htag hD hρ i Ω.carrier P original fresh
        hmO hO hmF hF f hf hfBound univ (mixedPrefixPaidCoefficient g L slot other) 31488
        (mixedPrefixPaidCoefficient_rankCoefficientOn g L Marked.normalizedRowLawsV3.1 clock mass slot other)
      change _ ≤ priceScale at hBound
      calc
        _ = |∫ w, ∫ q, integrand (q,w) ∂μ ∂ν| := by
          apply congrArg abs
          apply integral_congr_ae
          filter_upwards [] with w
          rw [prefixRankJoin_update slot v w]
        _ = |∫ q, ∫ w, integrand (q,w) ∂ν ∂μ| := congrArg abs (integral_integral_swap hI).symm
        _ = |∫ q, ∫ w, f q * mixedPrefixPaidCoefficient g L slot other q w *
            (∫ x, centeredSelf D q (original x) * centeredSelf D (freeQuantile D w) (fresh x)
              ∂(P : Measure Ω.carrier)) ∂ν ∂η| := by
          congr 1
          have hSub : J ∩ cdfBand D i = J := Set.inter_eq_left.mpr (fun q hq => (hBand hq).1)
          have hMeasure : η.restrict J = μ := by
            rw [Measure.restrict_restrict hJ,hSub]
          rw [← hMeasure, ← integral_indicator hJ]
          apply integral_congr_ae
          filter_upwards [] with q
          by_cases hq : q ∈ J
          · rw [indicator_of_mem hq]
            apply integral_congr_ae
            filter_upwards [hExact q] with w hw
            simp only [integrand, f, indicator_of_mem hq] at *
            rw [hw,mul_assoc]
          · simp [f, hq]
        _ ≤ priceScale := hBound
    have hFullI := (scheduledPrefixRow_integrable g L clock mass J a ha hAmp).swap.integral_prod_left
    let outer (v : OtherPrefixRanks slot × ℝ) :=
      ∫ q, a q * scheduledPrefixRow g L q ((splitPayingSlot slot).symm v) ∂μ
    have hInv := prefixRankJoin_preserving D slot
    have hOuter : Integrable outer (ν₀.prod ν) :=
      (hInv.integrable_comp_emb (splitPayingSlot slot).symm.measurableEmbedding).2 hFullI
    calc
      _ = |∫ v, outer v ∂ν₀.prod ν| := by
        congr 1
        exact (hInv.integral_comp (splitPayingSlot slot).symm.measurableEmbedding _).symm
      _ = |∫ v, ∫ w, outer (v,w) ∂ν ∂ν₀| := congrArg abs (integral_prod outer hOuter)
      _ ≤ priceScale * ν₀.real univ := by
        rw [← Real.norm_eq_abs]
        exact norm_integral_le_of_norm_le_const (.of_forall fun v => by
          rw [Real.norm_eq_abs]
          exact hpay v)
      _ ≤ priceScale := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (prefixUnpaidRankMass D slot) hScale

theorem singleForkMixedPrefixesScheduledPriceV1_of_pins
    (transport : VarianceMapTransportStatement) (pins : SingleProjectionRanksStatement) :
    SingleForkMixedPrefixesScheduledPriceV1Statement :=
  singleForkMixedPrefixesScheduledPrice_of_nativeRowsV1 transport
    (mixedPrefixScheduledRowPrice_of_pinsV1 transport pins)

end SKUpper.Route
