module
public import FlankCenter
public import UShortTail

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology

namespace SKSharp.UpperFlank
noncomputable section

def rawPlanted (D : Trial) (q : Level) (z : Sample D) : ℝ :=
  2*spinScore D q z-expectedSelfOverlap D q

theorem rawPlanted_joint (D : Trial) : Measurable (Function.uncurry (rawPlanted D)) := by
  let f : Level × Sample D → ℝ := fun z => spinScore D z.1 z.2
  let g : Level × Sample D → ℝ := fun z => expectedSelfOverlap D z.1
  have hf : Measurable f := measurable_uncurry_vectorMeasureOverlapScore D.profile.val D.β
    (oldTime D) (oldTimeBound D)
  have hello : Continuous (expectedSelfOverlap D) := continuous_vectorMeanOverlap D.profile.val D.β
    (oldTime D) D.s (oldTimeBound D)
  have hg : Measurable g := hello.measurable.comp measurable_fst
  exact (hf.const_mul 2).sub hg

theorem rawPlanted_bound (D : Trial) (q : Level) (z : Sample D) : |rawPlanted D q z| ≤ 4 := by
  unfold rawPlanted
  rw [← Path.Y_eq D q z]
  exact Path.Y_bound D q z

theorem rawPlanted_mean (D : Trial) (hN : 2 ≤ D.N) (hρ : 0 < D.ρ) (q : Level) :
    (∫ z, rawPlanted D q z ∂physicalLaw D) = 0 := by
  have hScore : Measurable (spinScore D q) := measurable_vectorMeasureOverlapScore
    D.profile.val D.β (oldTime D) (oldTimeBound D) q
  have hm : Measurable (rawPlanted D q) := (hScore.const_mul 2).sub_const _
  rw [← Thermal.integralCompletion (Ω := Sample D) (physicalLaw D) (f:=rawPlanted D q) hm]
  exact (integral_congr_ae (.of_forall fun z => (Path.Y_eq D q z).symm)).trans (Flank.Y_center hN hρ q)

theorem rawPlanted_minus_prefix (D : Trial) (q : Level) (z : Sample D) :
    rawPlanted D q z-centeredSelf D q z = 2*centeredScore D q z := by
  unfold rawPlanted centeredSelf centeredScore
  ring

set_option maxHeartbeats 800000 in
theorem band_slope_bound (D : Trial) (hD : MomentTrial D) {q : Level}
    (hq : q ∈ freeSupport D) (hqi : q ∈ physicalInterior) :
    meanHessianSquare D q ≤ 4/clockMass D.N D.β D.ρ := by
  obtain ⟨_,_,_,f,_,hf,hd⟩ := spinMomentsBracketsMeanEvolution_of_base D hD.1 hD.2.2.1
  have hc : (q:ℝ) ∈ Ioo (0:ℝ) 1 := hqi
  have h := norm_deriv_le_of_lip' (f := f) (x₀ := (q:ℝ)) (C := 4) (by norm_num) (by
    filter_upwards [Ioo_mem_nhds hc.1 hc.2] with x hx
    let p : Level := ⟨x,hx.1.le,hx.2.le⟩
    rw [Real.norm_eq_abs,Real.norm_eq_abs,← show (p:ℝ) = x from rfl,hf p,hf q]
    exact hD.2.2.2 q hq p)
  rw [(hd q).deriv,Real.norm_eq_abs] at h
  exact (le_div_iff₀ (Energy.clockMass_pos D hD.2.2.1)).mpr
    (by simpa only [mul_comm] using (le_abs_self _).trans h)

set_option maxHeartbeats 1050000 in
theorem rawPlanted_band_square (D : Trial) (hD : MomentTrial D) {v K : ℝ} (hv : 0 < v)
    {f : Level → ℝ} (hf : Measurable f) (hK : 0 ≤ K) (hB : ∀ q, |f q| ≤ K)
    (hSupport : ∀ᵐ q ∂freeMeasure D, f q ≠ 0 → q ∈ freeSupport D ∧ q ∈ physicalInterior ∧ v ≤ cdf D q) :
    (∫ z, (∫ q, f q*rawPlanted D q z ∂freeMeasure D)^2 ∂physicalLaw D) ≤
      (16/(clockMass D.N D.β D.ρ*v))*(∫ q, f q^2 ∂freeMeasure D) := by
  let ν := freeMeasure D
  let P := physicalLaw D
  let G := weightedPlantedScore D f
  let Y := rawPlanted D
  let e := Thermal.scoreEnergy D
  have hN := hD.1
  have hρ := hD.2.2.1
  have hν : IsFiniteMeasure ν := parisiFreeMeasure_finite D.profile.val D.s
  have hP : IsProbabilityMeasure P := vectorMeasureSpinPathLaw_probability ..
  have hfI : Integrable f ν := Integrable.of_bound hf.aestronglyMeasurable K
    (.of_forall fun q => by rw [Real.norm_eq_abs]; exact hB q)
  have hm : Measurable (Thermal.freeScore D f) :=
    measurable_vectorMeasureWeightedOverlapScore D.profile.val D.s D.β (oldTime D) (oldTimeBound D) f hf
  let F (p : Level × Sample D) := f p.1*Y p.1 p.2
  have hF : Measurable F := (hf.comp measurable_fst).mul (rawPlanted_joint D)
  have hFI : Integrable F (ν.prod P) := Integrable.of_bound hF.aestronglyMeasurable (4*K)
    (.of_forall fun p => by
      change |f p.1*Y p.1 p.2| ≤ 4*K
      rw [abs_mul,mul_comm 4 K]
      exact mul_le_mul (hB p.1) (rawPlanted_bound D p.1 p.2) (abs_nonneg _) hK)
  have hG0 : (∫ z, G z ∂P) = 0 := by
    change (∫ z, ∫ q, F (q,z) ∂ν ∂P) = 0
    rw [← integral_integral_swap hFI]
    change (∫ q, ∫ z, f q*rawPlanted D q z ∂physicalLaw D ∂ν) = 0
    simp_rw [integral_const_mul,rawPlanted_mean D hN hρ,mul_zero]
    simp
  have hV₀ : variance G P ≤ 4*(∫ q, f q^2*e q ∂ν) := by
    unfold G P
    rw [Thermal.weightedPlantedScore_affine D hN hρ hfI,
      variance_sub_const (hm.const_mul 2).aestronglyMeasurable,variance_const_mul]
    simpa only [show (2:ℝ)^2=4 by norm_num] using
      (mul_le_mul_of_nonneg_left (Thermal.freeScore_variance D hN hρ hf hK hB) (by norm_num : (0:ℝ)≤4))
  have hGm : Measurable G := (hF.stronglyMeasurable.integral_prod_left' (μ:=ν)).measurable
  have hM : 0 < clockMass D.N D.β D.ρ*v := mul_pos (Energy.clockMass_pos D hρ) hv
  have hEi : Integrable (fun q => f q^2*e q) ν := (Thermal.scoreEnergy_integrable D hN hρ).bdd_mul
    (c:=K^2) (hf.pow_const 2).aestronglyMeasurable (.of_forall fun q => by
      rw [norm_pow,Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB q) 2)
  have hFi : Integrable (fun q => f q^2) ν := Integrable.of_bound (hf.pow_const 2).aestronglyMeasurable (K^2)
    (.of_forall fun q => by rw [norm_pow,Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB q) 2)
  have hPrice : (∫ q, f q^2*e q ∂ν) ≤ (4/(clockMass D.N D.β D.ρ*v))*(∫ q, f q^2 ∂ν) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hEi (hFi.const_mul _) ?_
    filter_upwards [hSupport] with q hq
    by_cases hz : f q = 0
    · simp [hz]
    obtain ⟨hS,hI,hv'⟩ := hq hz
    rw [mul_comm (4/(clockMass D.N D.β D.ρ*v))]
    have hBound : e q ≤ (4/clockMass D.N D.β D.ρ)/v :=
      div_le_div₀ (div_nonneg (by norm_num) (Energy.clockMass_pos D hρ).le)
        (band_slope_bound D hD hS hI) hv hv'
    exact mul_le_mul_of_nonneg_left (hBound.trans_eq (by ring)) (sq_nonneg _)
  change (∫ z, G z^2 ∂P) ≤ _
  rw [← show variance G P = (∫ z, G z^2 ∂P) from by
    rw [variance_eq_integral hGm.aemeasurable,hG0]; simp]
  exact (hV₀.trans (mul_le_mul_of_nonneg_left hPrice (by norm_num))).trans_eq (by ring)

end
end SKSharp.UpperFlank
