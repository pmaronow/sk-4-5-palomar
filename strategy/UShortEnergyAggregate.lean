module
public import UShortMixedHigh
public import UOrderedPin
public import MovingTrace

@[expose] public section

open MeasureTheory Set SKUpper
open scoped ENNReal

namespace SKSharp.UpperFlank
noncomputable section

open SKSharp.Path SKSharp.Moving SKSharp.Thermal

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

theorem pair_innovation_mass {T : Type*} [MeasurableSpace T] (D : Trial) (hD : MomentTrial D)
    (χ : Measure T) [IsFiniteMeasure χ] {q t : T → Level}
    (hq : Measurable q) (ht : Measurable t) {v W : ℝ} (hv : 0 < v)
    (hCar : ∀ᵐ z ∂χ, q z ∈ pinCarrier D v) :
    weightedMixedMoment D χ q t W 0 ≤
      4/(clockMass D.N D.β D.ρ*v)*χ.real univ := by
  let P := law D
  let _ : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  let M := clockMass D.N D.β D.ρ
  have hM := Energy.clockMass_pos D hD.2.2.1
  let f (z : T×Point D) := innovation D (q z.1) z.2*(Y D (t z.1) z.2/W)^0
  have hInt : Integrable f (χ.prod P) := (mixedMoment_integrand D χ hq ht W 0).2.2
  change (∫ z,f z ∂χ.prod P) ≤ _
  rw [integral_prod f hInt]
  have hBound (u : Level) (hu : u ∈ pinCarrier D v) :
      meanEnergy D u ≤ 4/(M*v) := by
    have hScore := Moving.energy_le_score D hD.1 hD.2.2.1 u
    unfold scoreEnergy at hScore
    have hA := band_slope_bound D hD hu.1 hu.2.1
    calc
      _ ≤ (4/M)/cdf D u := hScore.trans (div_le_div_of_nonneg_right hA (hv.le.trans hu.2.2))
      _ ≤ (4/M)/v := div_le_div_of_nonneg_left (by positivity) hv hu.2.2
      _ = _ := div_div _ _ _
  have hE : (∫ z,∫ ω,f (z,ω) ∂P ∂χ) ≤ ∫ _ : T,4/(M*v) ∂χ := by
    apply integral_mono_ae hInt.integral_prod_left (integrable_const _)
    filter_upwards [hCar] with z hz
    simpa only [f,pow_zero,mul_one,meanEnergy,P] using hBound (q z) hz
  simpa only [integral_const,smul_eq_mul,mul_comm (χ.real _)] using hE

theorem weighted_mixed_sum_le {T I : Type*} [MeasurableSpace T] [Fintype I]
    (D : Trial) (χ : Measure T) [IsFiniteMeasure χ] (ν : I → Measure T)
    [∀ i, IsFiniteMeasure (ν i)] (hCover : χ ≤ ∑ i, ν i) {q t : T → Level}
    (hq : Measurable q) (ht : Measurable t) (W : ℝ) (J : ℕ) :
    weightedMixedMoment D χ q t W (2*J) ≤
      ∑ i, weightedMixedMoment D (ν i) q t W (2*J) := by
  let P := law D
  let _ : IsProbabilityMeasure P := by unfold P Path.law; infer_instance
  let f (z : T×Point D) := innovation D (q z.1) z.2*(Y D (t z.1) z.2/W)^(2*J)
  have hInt (i : I) : Integrable f ((ν i).prod P) := (mixedMoment_integrand D (ν i) hq ht W (2*J)).2.2
  have he : (∑ i,ν i).prod P = ∑ i,(ν i).prod P := by
    rw [← Measure.sum_fintype,Measure.prod_sum_left,Measure.sum_fintype]
  have hDom : χ.prod P ≤ ∑ i,(ν i).prod P := he ▸ Measure.prod_mono hCover le_rfl
  have hI : Integrable f (∑ i,(ν i).prod P) :=
    integrable_finsetSum_measure.mpr fun i _ => hInt i
  have h := integral_mono_measure hDom (f:=f) (.of_forall fun z => by
    unfold f
    rw [pow_mul]
    exact mul_nonneg (innovation_nonneg D _ _) (pow_nonneg (sq_nonneg _) _)) hI
  rw [integral_finsetSum_measure (fun i _ => hInt i)] at h
  exact h

theorem weighted_mixed_high_scale {T I : Type*} [MeasurableSpace T] [Fintype I]
    (D : Trial) (χ : Measure T) [IsFiniteMeasure χ] (ν : I → Measure T)
    [∀ i, IsFiniteMeasure (ν i)] (hCover : χ ≤ ∑ i, ν i) {q t : T → Level}
    (hq : Measurable q) (ht : Measurable t) {A W v K C₀ C₁ M : ℝ}
    (hA : 1 ≤ A) (hW : 0 < W) (hW₁ : W ≤ 1) (hv : 0 ≤ v) (hv₁ : v ≤ 1)
    (hK : 0 ≤ K) (hK' : K ≤ 4*A^2) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hM : 0 < M)
    (hCount : (Fintype.card I:ℝ) ≤ C₀*(1+v/W)) (J : ℕ)
    (hMom : ∀ i, weightedMixedMoment D (ν i) q t W (2*J) ≤ C₁*K*A^4*W/M) :
    weightedMixedMoment D χ q t W (2*J) ≤ (8*C₀*C₁)*A^6/M := by
  have hA₀ : 0 ≤ A := zero_le_one.trans hA
  have hAll := weighted_mixed_sum_le D χ ν hCover hq ht W J
  refine hAll.trans ((Finset.sum_le_sum (fun i _ => hMom i)).trans ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  calc
    _ ≤ (C₀*(1+v/W))*(C₁*K*A^4*W/M) :=
      mul_le_mul_of_nonneg_right hCount (by positivity)
    _ = C₀*C₁*K*A^4*(W+v)/M := by field_simp [hW.ne',hM.ne']
    _ ≤ C₀*C₁*(4*A^2)*A^4*2/M := by
      apply div_le_div_of_nonneg_right _ hM.le
      exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK' (by positivity)) (by positivity))
        (show W+v ≤ 2 by linarith only [hW₁,hv₁]) (by positivity) (by positivity)
    _ = _ := by ring

def sharpMixedPrice (C₀ C₁ : ℝ) : ℝ :=
  C₀^(1-1/(2048:ℝ))*C₁^(1/(2048:ℝ))

theorem weighted_mixed_sharp {T : Type*} [MeasurableSpace T] (D : Trial)
    (χ : Measure T) [IsFiniteMeasure χ] {q t : T → Level}
    (hq : Measurable q) (ht : Measurable t) {A M W C₀ C₁ : ℝ}
    (hA : 1 ≤ A) (hM : 0 < M) (hW : 0 < W) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hZero : weightedMixedMoment D χ q t W 0 ≤ C₀/M)
    (hHigh : weightedMixedMoment D χ q t W (2*2048) ≤ C₁*A^6/M) :
    weightedMixedMoment D χ q t W 2 ≤ sharpMixedPrice C₀ C₁*A^(1/200:ℝ)/M := by
  have he₀ : 0 ≤ weightedMixedMoment D χ q t W 0 := by
    unfold weightedMixedMoment
    apply integral_nonneg
    intro z
    change (0:ℝ) ≤ innovation D (q z.1) z.2*(Y D (t z.1) z.2/W)^0
    simpa only [pow_zero,mul_one] using innovation_nonneg D (q z.1) z.2
  have he : 0 ≤ weightedMixedMoment D χ q t W (2*2048) := by
    unfold weightedMixedMoment
    apply integral_nonneg
    intro z
    change (0:ℝ) ≤ innovation D (q z.1) z.2*(Y D (t z.1) z.2/W)^(2*2048)
    rw [pow_mul]
    exact mul_nonneg (innovation_nonneg D _ _) (pow_nonneg (sq_nonneg _) _)
  have h := weighted_mixed_interpolate D χ hq ht hW (J:=2048) (by decide)
  refine h.trans ?_
  have hS := weighted_power_scale (J:=2048) (by decide) hM hA hC₀ hC₁ he₀ he hZero
    (by rw [show (6:ℝ) = (6:ℕ) by norm_num,Real.rpow_natCast]; exact hHigh : _ ≤ C₁*A^(6:ℝ)/M)
  refine hS.trans ?_
  unfold sharpMixedPrice
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)) (by positivity)) hM.le

end
end SKSharp.UpperFlank
