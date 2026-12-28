module
public import SKUpper.Assemblies.VI.MixedPrefixFixedLawBandPriceV1
public import SKUpper.Assemblies.VI.ReservedRawFixedJointMeasuredGroupingV1
import all SKUpper.Assemblies.VI.ReservedStrictEarlyBranchExteriorPricingV1
import all SKUpper.Assemblies.III.ColumnPrivateFreePriceV3
import all SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6
import all SKUpper.Assemblies.VI.ReservedClassSevenRawCoverBoundsV3

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped Classical ENNReal

namespace SKUpper.Route

open private strictEarlyBranchIntegral_eq_cdfBands from SKUpper.Assemblies.VI.ReservedStrictEarlyBranchExteriorPricingV1
open private cdfBandIndices cdfBand_count from SKUpper.Assemblies.III.ColumnPrivateFreePriceV3
open private measurable_centeredSelfV6 from SKUpper.Assemblies.III.PairedSiteHeatMeasurabilityV6
open private centeredSelf_abs_le_one from SKUpper.Assemblies.VI.ReservedClassSevenRawCoverBoundsV3

private theorem mixedPrefixFloor {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (htag : tag ≠ .ordinary) (hD : SectionFive D K tag) : (D.N : ℝ)⁻¹ ≤ D.s := by
  cases tag with
  | ordinary => exact (htag rfl).elim
  | hard =>
    obtain ⟨_,_,standing,_,μ,hFloor,_,_⟩ := hD
    rw [hFloor]
    exact standing.2.2.2.2.2.2.2.2.2.2.2
  | middle =>
    obtain ⟨_,_,standing,_,hFloor,_,_,_⟩ := hD
    rw [hFloor]
    exact standing.2.2.2.2.2.2.2.2.2.2.2

private theorem mixedPrefix_secondPrecision {D : Trial} (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) :
    (D.N : ℝ)^(-(2 : ℝ)) ≤ D.β^2 * (clockMass D.N D.β D.ρ)⁻¹ := by
  have hDpos : 0 < (D.N : ℝ) := Nat.cast_pos.mpr D.positiveSize
  have hN₁ : (1 : ℝ) ≤ D.N := by exact_mod_cast (show 1 ≤ D.N by omega)
  have hBn : 0 ≤ D.β^2 := sq_nonneg _
  have hM : 0 < clockMass D.N D.β D.ρ := mul_pos hDpos
    (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)
  rw [Real.rpow_neg hDpos.le, show (D.N : ℝ)^(2 : ℝ) = (D.N : ℝ)^2 by norm_num,
    ← div_eq_mul_inv, inv_eq_one_div]
  apply (div_le_div_iff₀ (sq_pos_of_pos hDpos) hM).mpr
  calc
    1 * clockMass D.N D.β D.ρ ≤ (D.N : ℝ)*D.β^2 := by
      rw [one_mul, clockMass, fieldSpeed]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hBn D.timeRange.2) hDpos.le
    _ = D.β^2 * (D.N : ℝ) := mul_comm _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_self_pow₀ hN₁ (by decide : 2 ≠ 0)) hBn

set_option maxHeartbeats 1200000 in

theorem mixedPrefixFixedLawAllBandsPriceV1
    (pins : SingleProjectionRanksStatement) (β : ℝ) (hβ : 1 < β) :
    ∃ A p : ℝ, 0 < A ∧ 0 ≤ p ∧
      ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), D.β = β →
        tag ≠ .ordinary → SectionFive D K tag → 0 < D.ρ → ∀ (i : ℕ),
      ∀ (Ω : Type) [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
        (original fresh : Ω → Sample D),
        Measurable original → (P : Measure Ω).map original = physicalLaw D →
        Measurable fresh → (P : Measure Ω).map fresh = physicalLaw D →
      ∀ (f : Level → ℝ), Measurable f → (∀ q, |f q| ≤ 1) →
      ∀ (S : Set (Level × ℝ)) (k : Level → ℝ → ℝ) (V : ℝ),
        RankCoefficientOn D S k V →
        |∫ q, ∫ w, f q * k q w *
            (∫ x, centeredSelf D q (original x) * centeredSelf D (freeQuantile D w) (fresh x)
              ∂(P : Measure Ω)) ∂freeRanks D.s ∂((freeMeasure D).restrict (cdfBand D i))| ≤
          A * logSize D.N ^ p / clockMass D.N D.β D.ρ * V := by
  obtain ⟨A,p,hA,hp,price⟩ := mixedPrefixFixedLawBandPriceV1 pins β hβ
  let c := 1 + 1 / Real.log 2
  have hc : 0 < c := add_pos zero_lt_one (div_pos zero_lt_one (Real.log_pos one_lt_two))
  refine ⟨c * A * (1 + β^2),p+1,by positivity,by positivity,?_⟩
  intro D K tag hβD htag hFive hρ i Ω _ P original fresh hmO hO hmF hF f hf hfb S k V hK
  let μ := (freeMeasure D).restrict (cdfBand D i)
  let ν := freeRanks D.s
  let g (q : Level) (w : ℝ) :=
    f q * k q w * ∫ x, centeredSelf D q (original x) *
      centeredSelf D (freeQuantile D w) (fresh x) ∂(P : Measure Ω)
  let bands := cdfBandIndices D
  let B (j : ℕ) := freeQuantile D ⁻¹' cdfBand D j
  have hβabs : β = D.β := hβD.symm
  have hN := hFive.2.1
  have hM : 0 < clockMass D.N D.β D.ρ := mul_pos (Nat.cast_pos.mpr D.positiveSize)
    (mul_pos (sq_pos_of_pos D.positiveBeta) hρ)
  have hL : 0 < logSize D.N := by
    unfold logSize
    exact add_pos_of_pos_of_nonneg zero_lt_one (Real.log_nonneg
      (by linarith [Nat.cast_nonneg (α := ℝ) D.N]))
  have hQR : Measurable (freeQuantile D) :=
    QuantitativeFollowup.parisiFreeQuantile_measurable D.profile.val D.s
  let _ : IsFiniteMeasure (freeMeasure D) := QuantitativeFollowup.parisiFreeMeasure_finite D.profile.val D.s
  let _ : IsFiniteMeasure ν := ⟨by
    change (freeRanks D.s) univ < ⊤
    rw [freeRanks, Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  obtain ⟨Vs,Vt,hVs,hVt,hV,hKv,_⟩ := hK.2.2.2
  have hV₀ : 0 ≤ V := by linarith
  have hProd : Measurable (fun z : (Level × ℝ) × Ω =>
      centeredSelf D z.1.1 (original z.2) * centeredSelf D (freeQuantile D z.1.2) (fresh z.2)) := by
    have ho := measurable_mixedPrefixCenteredReadV1 D
      (fun z : (Level × ℝ) × Ω => z.1.1) (original ∘ Prod.snd)
      measurable_fst.fst (hmO.comp measurable_snd)
    have hr := measurable_mixedPrefixCenteredReadV1 D
      (fun z : (Level × ℝ) × Ω => freeQuantile D z.1.2) (fresh ∘ Prod.snd)
      (hQR.comp measurable_fst.snd) (hmF.comp measurable_snd)
    exact ho.mul hr
  have hg : Measurable (Function.uncurry g) := by
    exact ((hf.comp measurable_fst).mul hK.2.1).mul
      (hProd.stronglyMeasurable.integral_prod_right' (ν := (P : Measure Ω))).measurable
  have hgb (q : Level) (w : ℝ) : |g q w| ≤ V := by
    have hs : |∫ x, centeredSelf D q (original x) *
      centeredSelf D (freeQuantile D w) (fresh x) ∂(P : Measure Ω)| ≤ 1 := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (C := 1) (.of_forall fun x => ?_)).trans_eq ?_
      · rw [Real.norm_eq_abs,abs_mul]
        exact (mul_le_mul (centeredSelf_abs_le_one D _ _) (centeredSelf_abs_le_one D _ _)
          (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      · simp
    unfold g
    rw [abs_mul,abs_mul]
    calc
      _ ≤ 1*V*1 := by
        exact mul_le_mul (mul_le_mul (hfb q) ((hKv q w).trans (by linarith))
          (abs_nonneg _) zero_le_one) hs (abs_nonneg _) (by positivity)
      _ = V := by ring
  have hint : Integrable (Function.uncurry g) (μ.prod ν) :=
    Integrable.of_bound hg.aestronglyMeasurable V (.of_forall fun z => by
      rw [Real.norm_eq_abs]
      exact hgb z.1 z.2)
  have hSplit : (∫ q, ∫ w, g q w ∂ν ∂μ) =
      ∑ j ∈ bands, ∫ q, ∫ w in B j, g q w ∂ν ∂μ := by
    rw [← integral_finsetSum]
    · apply integral_congr_ae
      filter_upwards [hint.prod_right_ae] with q hq
      exact strictEarlyBranchIntegral_eq_cdfBands D (g q) hq
    · intro j hj
      exact (hint.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)).integral_prod_left
  have hCount : (bands.card : ℝ) ≤ c * logSize D.N := by
    have hFloor := mixedPrefixFloor htag hFive
    simpa [bands, c, Real.rpow_neg_one] using
      (cdfBand_count D (C₀ := 1) zero_lt_one (by simpa [Real.rpow_neg_one] using hFloor))
  have hEach (j : ℕ) : |∫ q, ∫ w in B j, g q w ∂ν ∂μ| ≤
      A * logSize D.N ^ p * ((clockMass D.N D.β D.ρ)⁻¹ +
        (D.N : ℝ)^(-(2:ℝ))) * V :=
    price D K tag hβD hN hFive i j Ω P original fresh hmO hO hmF hF f hf hfb S k V hK
  change |∫ q, ∫ w, g q w ∂ν ∂μ| ≤ _
  rw [hSplit]
  calc
    _ ≤ ∑ j ∈ bands, |∫ q, ∫ w in B j, g q w ∂ν ∂μ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ bands, A * logSize D.N ^ p *
        ((clockMass D.N D.β D.ρ)⁻¹ + (D.N : ℝ)^(-(2:ℝ))) * V :=
      Finset.sum_le_sum (fun j _ => hEach j)
    _ ≤ (c * logSize D.N) * (A * logSize D.N ^ p *
        ((clockMass D.N D.β D.ρ)⁻¹ + β^2 * (clockMass D.N D.β D.ρ)⁻¹) * V) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact (mixedPrefix_secondPrecision hN hρ).trans_eq (by rw [hβD])
    _ = _ := by rw [Real.rpow_add hL, Real.rpow_one, div_eq_mul_inv]; ring

end SKUpper.Route
