module
public import HeatChartSquare
public import ShortThermalPrefixSpine
public import Mathlib.MeasureTheory.Function.FactorsThrough

@[expose] public section

open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup SKUpper SKSharp.Heat
open Spine SKSharp.Path SKSharp.Energy
open scoped Classical NNReal

namespace SKSharp.Thermal
noncomputable section

set_option maxHeartbeats 650000

theorem vectorTrialObservation_adapted (D : Trial) (p : Level) :
    Measurable[vectorBrownianFiltration D.N (p:ℝ).toNNReal] (vectorTrialObservation D p) :=
  (stronglyMeasurable_initialVectorDisorder D.N (p:ℝ).toNNReal).measurable.prodMk
    ((stronglyAdapted_vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (p:ℝ).toNNReal).measurable)

theorem rawSidePair_adapted (D : Trial) (p q : Level) (H : PairSpin D → ℝ) :
    Measurable[brownianPast D p] (rawSidePair D p q H) := by
  unfold rawSidePair
  dsimp only
  split_ifs with hpq
  · exact stronglyMeasurable_condExp.measurable
  · apply (statePairRead_measurable D q H).comp
    exact ((vectorTrialObservation_adapted D q).mono ((vectorBrownianFiltration D.N).mono
      (Real.toNNReal_mono (le_of_not_gt hpq))) le_rfl).comp (comap_measurable Prod.fst)

theorem rawSidePair_bound_ae (D : Trial) (p q : Level) (H : PairSpin D → ℝ) {C : ℝ}
    (hC : ∀ z, ‖H z‖ ≤ C) : ∀ᵐ z ∂physicalLaw D, ‖rawSidePair D p q H z‖ ≤ C := by
  let P := physicalLaw D
  let F (z : Sample D) := statePairRead D q H (vectorTrialObservation D q z.1)
  let _ : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability _ _ _ _ _
  have hF (z : Sample D) : ‖F z‖ ≤ C := statePairRead_bound D q H hC (vectorTrialObservation D q z.1)
  have hFm : Measurable F := (statePairRead_measurable D q H).comp ((vectorTrialObservation_measurable D q).comp measurable_fst)
  have hFi := Integrable.of_bound (μ := P) hFm.aestronglyMeasurable C (.of_forall hF)
  unfold rawSidePair
  dsimp only
  by_cases hpq : p < q
  · simp only [ite_eq_left hpq]
    change ∀ᵐ z ∂P, ‖P[F | brownianPast D p] z‖ ≤ C
    have hi := condExp_mono hFi (integrable_const C) (.of_forall fun z => (abs_le.mp (hF z)).2) (m := brownianPast D p)
    have hj := condExp_mono (integrable_const (-C)) hFi (.of_forall fun z => (abs_le.mp (hF z)).1) (m := brownianPast D p)
    have hm : brownianPast D p ≤ (Prod.instMeasurableSpace : MeasurableSpace (Sample D)) := vectorSpinPast_le _ _
    rw [condExp_const hm] at hi hj
    filter_upwards [hi,hj] with z hi hj
    exact abs_le.mpr ⟨hj,hi⟩
  · simp only [ite_eq_right hpq]
    exact .of_forall hF

theorem standardSKSampleCompression_past (n : ℕ) (u : ℝ≥0) :
    @Measurable (AnisotropicDisorderBrownianSample n) (VectorDisorderBrownianSample n)
      (anisotropicBrownianFiltration n u) (vectorBrownianFiltration n u) standardSKSampleCompression := by
  change @Measurable (AnisotropicDisorderBrownianSample n) (VectorDisorderBrownianSample n)
    (anisotropicBrownianFiltration n u) (⨆ r ≤ u, MeasurableSpace.comap (vectorBrownianRecord (n := n) r) inferInstance)
    standardSKSampleCompression
  apply Measurable.of_comap_le
  simp_rw [MeasurableSpace.comap_iSup,MeasurableSpace.comap_comp]
  apply iSup₂_le
  intro r hr
  have h₀ := measurable_standardSKDisorderCompression.comp (measurable_anisotropicInitialDisorder (n := n) u)
  have h₁ := ((stronglyAdapted_anisotropicBrownian (n := n) r).measurable).mono
    ((anisotropicBrownianFiltration n).mono hr) le_rfl
  have hφ : Measurable[anisotropicBrownianFiltration n u] (vectorBrownianRecord r ∘ standardSKSampleCompression) :=
    h₀.prodMk h₁
  exact hφ.comap_le

def prefixWeightClip (C x : ℝ) : ℝ := max (-C) (min C x)

theorem prefixWeightClip_eq (C : ℝ) {x : ℝ} (hx : ‖x‖ ≤ C) : prefixWeightClip C x = x := by
  unfold prefixWeightClip
  rw [Real.norm_eq_abs] at hx
  rw [min_eq_right (abs_le.mp hx).2,max_eq_right (abs_le.mp hx).1]

theorem prefixWeightClip_bound (C : ℝ) (hC : 0 ≤ C) (x : ℝ) : ‖prefixWeightClip C x‖ ≤ C := by
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith only [hC]) (min_le_left _ _)⟩

theorem prefixWeightLift (D : Trial) (ht : 0 < D.ρ) (p : Level)
    {H : Sample D → ℝ} (hH : Measurable[brownianPast D p] H)
    {C : ℝ} (hC : 0 ≤ C) (hHb : ∀ᵐ z ∂physicalLaw D, ‖H z‖ ≤ C) :
    ∃ W : AnisotropicDisorderBrownianSample D.N → ℝ,
      Measurable[anisotropicBrownianFiltration D.N (p:ℝ).toNNReal] W ∧
        (∀ z, ‖W z‖ ≤ C) ∧
        (fun ω => W ω.1) =ᵐ[trialNativeLaw D ht] H ∘ standardSKMarkedCompression := by
  have hm : @Measurable (Sample D) ℝ
      ((vectorBrownianFiltration D.N (p:ℝ).toNNReal).comap Prod.fst) inferInstance H := hH
  obtain ⟨F,hF,hHF⟩ := @Measurable.exists_eq_measurable_comp (Sample D) (VectorDisorderBrownianSample D.N) ℝ
    (vectorBrownianFiltration D.N (p:ℝ).toNNReal) Prod.fst H _ _ _ hm
  let W (x : AnisotropicDisorderBrownianSample D.N) := prefixWeightClip C (F (standardSKSampleCompression x))
  have hW : Measurable[anisotropicBrownianFiltration D.N (p:ℝ).toNNReal] W :=
    measurable_const.max (measurable_const.min (hF.comp (standardSKSampleCompression_past D.N (p:ℝ).toNNReal)))
  refine ⟨W,hW,(fun z => prefixWeightClip_bound C hC (F (standardSKSampleCompression z))),?_⟩
  have he : ∀ᵐ z ∂trialNativeLaw D ht, ‖H (standardSKMarkedCompression z)‖ ≤ C := by
    have hmap : MeasurePreserving (standardSKMarkedCompression (n := D.N)) (trialNativeLaw D ht) (physicalLaw D) :=
      ⟨measurable_standardSKMarkedCompression,trialNativeLaw_compression D ht⟩
    exact hmap.quasiMeasurePreserving.ae hHb
  filter_upwards [he] with z hz
  rw [show W z.1 = prefixWeightClip C (H (standardSKMarkedCompression z)) by rw [hHF]; rfl]
  exact prefixWeightClip_eq C hz

end
end SKSharp.Thermal
