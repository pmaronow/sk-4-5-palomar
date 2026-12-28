module
public import UShortSquareLedger
public import SKUpper.W.K_II_10_1_centeredPairingV2_733345f666e5.Main
import all SKUpper.Assemblies.II.UnaryPlantedGradientPriceV2
import Batteries.Tactic.OpenPrivate

@[expose] public section

open MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal NNReal

namespace SKSharp.UpperFlank
noncomputable section

open private unary_variance_from_pairing trace_price_of_moment from SKUpper.Assemblies.II.UnaryPlantedGradientPriceV2

private theorem signed_measure_readout {X : Type} [MeasurableSpace X]
    (η : Measure X) [IsFiniteMeasure η] :
    η.toSignedMeasure.totalVariation = η ∧ ∀ f : X → ℝ, signedIntegral η.toSignedMeasure f = ∫ x,f x ∂η := by
  let J : JordanDecomposition X := ⟨η,0,Measure.MutuallySingular.zero_right⟩
  have h : η.toSignedMeasure = J.toSignedMeasure := by simp [J,JordanDecomposition.toSignedMeasure,Measure.toSignedMeasure_zero]
  have hJ := SignedMeasure.toJordanDecomposition_eq h
  refine ⟨?_,fun f => ?_⟩
  · rw [SignedMeasure.totalVariation,hJ]; exact add_zero η
  · rw [signedIntegral,hJ]; simp [J]

private theorem unary_support_trace : SupportTraceStatement :=
  supportTrace_of_deps native.spin
    (SKUpper.W.K_II_4_slope_206324a1540e.main spinMomentsBracketsMeanEvolution_of_base)
    (SKUpper.W.K_II_4_trace_8eac066918e0.main native.spin.2.1)

set_option maxHeartbeats 1400000 in
theorem anchored_planted_submeasure_variance (D : Trial) (hD : MomentTrial D) {v : ℝ} (hv : 0 < v)
    {η : Measure Level} (hη : η ≤ freeMeasure D) (hC : ∀ᵐ q : Level ∂η, v ≤ cdf D q)
    {w : Level → ℝ} (hw : Measurable w) (hW : ∀ q, |w q| ≤ 1)
    {φ : ℝ → ℝ} (hφ : LipschitzWith 1 φ) (hφ₀ : φ 0 = 0) :
    variance (fun z => ∫ q, w q*φ (rawPlanted D q z) ∂η) (physicalLaw D) ≤
      16/(clockMass D.N D.β D.ρ*v)*η.real univ := by
  let ν := freeMeasure D
  let _ : IsFiniteMeasure ν := freeMeasure_finite_reserve D
  let _ : IsFiniteMeasure η := isFiniteMeasure_of_le ν hη
  let Λ := η.toSignedMeasure
  let Ψ (p : Level×(ℝ×ℝ)) := w p.1 * φ p.2.1
  let d (q : Level) := (η.rnDeriv ν q).toReal
  obtain ⟨hVar,hRead⟩ := signed_measure_readout η
  have hΨ : Measurable Ψ := (hw.comp measurable_fst).mul (hφ.continuous.measurable.comp measurable_snd.fst)
  have hΨ₀ (q : Level) : Ψ (q,(0,0)) = 0 := by simp [Ψ,hφ₀]
  have hAnchored : AnchoredPinTest Λ.totalVariation 1 Ψ := by
    refine ⟨?_,fun _ x => (LipschitzWith.const (α:=ℝ) (w _*φ x)).weaken (by simp),?_⟩
    · intro q y
      apply LipschitzWith.of_dist_le_mul
      intro x x'
      have h := hφ.dist_le_mul x x'
      rw [Real.dist_eq]
      change |w q*φ x-w q*φ x'| ≤ (1:ℝ≥0)*dist x x'
      rw [← mul_sub,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hW q)).trans
        (by simpa only [Real.dist_eq] using h)
    · intro x y
      exact ((hw.mul_const (φ x)).sub (hw.mul_const (φ 0))).aemeasurable
  have hdM : Measurable d := (Measure.measurable_rnDeriv η ν).ennreal_toReal
  have hd₀ (q : Level) : 0 ≤ d q := ENNReal.toReal_nonneg
  have hd₁ : ∀ᵐ q ∂ν, d q ≤ 1 := (Measure.rnDeriv_le_one_of_le hη).mono fun q hq =>
    (ENNReal.toReal_mono ENNReal.one_ne_top hq).trans_eq ENNReal.toReal_one
  have hdLp : MemLp d 2 ν := (MemLp.of_bound hdM.aestronglyMeasurable 1
    (hd₁.mono fun q hq => by rw [Real.norm_of_nonneg (hd₀ q)]; exact hq)).mono_exponent le_top
  have hdI := hdLp.integrable one_le_two
  have hAc : η ≪ ν := Measure.absolutelyContinuous_of_le hη
  have hΨA : Λ.totalVariation ≪ ν := by change η.toSignedMeasure.totalVariation ≪ ν; rw [hVar]; exact hAc
  have hPair := SKUpper.W.K_II_10_1_centeredPairingV2_733345f666e5.main markedLimitNative
  have h := unary_variance_from_pairing hPair D hD.1 hD.2.2.1 Λ 1 Ψ hΨ hAnchored hΨ₀ hΨA
  change (let d' := fun q => (η.toSignedMeasure.totalVariation.rnDeriv ν q).toReal;
    MemLp d' 2 ν → variance (unaryPlantedPayoff D Λ Ψ) (physicalLaw D) ≤ unaryPlantedTracePrice D 1 d') at h
  rw [hVar] at h
  have hPrice := trace_price_of_moment unary_support_trace markedLimitNative D hD (1:ℝ≥0) d hdLp
  have hCost : (∫ q, d q^2/cdf D q ∂ν) ≤ η.real univ/v := by
    have hdMass : (∫ q,d q ∂ν) = η.real univ := by
      have hRd := integral_toReal_rnDeriv_mul hAc (f:=fun _ => (1:ℝ))
      simpa only [d,mul_one,integral_const,smul_eq_mul,mul_one] using hRd
    rw [← hdMass,← integral_div]
    have hFloor (q : Level) : 0 < cdf D q := D.floorRange.1.trans_le
      (QuantitativePaper.parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property q)
    refine integral_mono_of_nonneg (.of_forall fun q => div_nonneg (sq_nonneg _) (hFloor q).le) (hdI.div_const _) ?_
    filter_upwards [hd₁,Measure.ae_rnDeriv_ne_zero_imp_of_ae ν hC] with q hq hRange
    by_cases hz : η.rnDeriv ν q = 0
    · simp [d,hz]
    have hSquare : d q^2 ≤ d q := by rw [pow_two]; exact mul_le_of_le_one_right (hd₀ q) hq
    exact (div_le_div_of_nonneg_left (sq_nonneg _) hv (hRange hz)).trans
      (div_le_div_of_nonneg_right hSquare hv.le)
  have hPay : unaryPlantedPayoff D Λ Ψ = fun z => ∫ q,w q*φ (rawPlanted D q z) ∂η := by
    ext z
    exact hRead _
  rw [← hPay]
  refine (h hdLp).trans ?_
  have hM : 0 < clockMass D.N D.β D.ρ := Energy.clockMass_pos D hD.2.2.1
  calc
    _ ≤ (16/clockMass D.N D.β D.ρ)*(∫ q,d q^2/cdf D q ∂ν) := by
      simpa only [unaryPlantedTracePrice,NNReal.coe_one,one_pow,mul_one] using hPrice
    _ ≤ (16/clockMass D.N D.β D.ρ)*(η.real univ/v) := mul_le_mul_of_nonneg_left hCost (by positivity)
    _ = _ := by ring

theorem short_clip_lipschitz (H : ℝ) : LipschitzWith 1 (SKUpper.clip H) :=
  (LipschitzWith.id.const_min H).const_max (-H)

theorem anchored_clipped_submeasure_variance (D : Trial) (hD : MomentTrial D) {v H : ℝ}
    (hv : 0 < v) (hH : 0 ≤ H) {η : Measure Level} (hη : η ≤ freeMeasure D) (hC : ∀ᵐ q : Level ∂η, v ≤ cdf D q)
    {w : Level → ℝ} (hw : Measurable w) (hW : ∀ q, |w q| ≤ 1) :
    variance (fun z => ∫ q, w q*SKUpper.clip H (rawPlanted D q z) ∂η) (physicalLaw D) ≤
      16/(clockMass D.N D.β D.ρ*v)*η.real univ :=
  anchored_planted_submeasure_variance D hD hv hη hC hw hW (short_clip_lipschitz H)
    (by unfold SKUpper.clip; rw [min_eq_right hH,max_eq_right (neg_nonpos.mpr hH)])

end
end SKSharp.UpperFlank
