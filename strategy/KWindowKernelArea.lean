module
public import KWindowKernelEnd

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Thermal

set_option backward.isDefEq.respectTransparency false

private theorem areaFactor_norm {β B : ℝ} {R : ℕ → ℝ} (hB : β^2≤B^2)
    (hR : JetCaps β R) (hR₀ : ∀ j,0≤R j) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    (l a b : ℝ) :
    ‖parisiCDF μ l*kernelSampleProduct β μ P Q l a b‖ ≤ kernelSampleCap B R P*kernelSampleCap B R Q := by
  rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ l)]
  refine (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ l)).trans ?_
  refine (norm_integral_le_of_norm_le_const (μ := canonicalBrownianMeasure)
    (f := fun ω : Paper.BrownianSample => kernelSample β μ P l a ω*kernelSample β μ Q l b ω)
    (C := kernelSampleCap B R P*kernelSampleCap B R Q) ?_).trans_eq ?_
  · exact .of_forall fun ω => by
      rw [norm_mul]
      exact mul_le_mul (kernelSample_cap_common hB hR μ P l a ω) (kernelSample_cap_common hB hR μ Q l b ω)
        (norm_nonneg _) (kernelSampleCap_nonneg B hR₀ P)
  · rw [probReal_univ,mul_one]

private theorem intervalIntegrable_kernelArea {β B : ℝ} {R : ℕ → ℝ} (hβ : β≠0) (hB : β^2≤B^2)
    (hR : JetCaps β R) (hR₀ : ∀ j,0≤R j) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    (a b c d : ℝ) :
    IntervalIntegrable (fun l => parisiCDF μ l*kernelSampleProduct β μ P Q l a b) volume c d := by
  have hm : Measurable (fun l : ℝ => kernelSampleProduct β μ P Q l a b) :=
    ((continuous_kernelSampleProduct β hβ μ P Q).comp (show Continuous (fun l : ℝ => (l,a,b)) by fun_prop)).measurable
  exact (intervalIntegrable_const (c := kernelSampleCap B R P*kernelSampleCap B R Q)).mono_fun'
    ((parisiCDF_measurable μ).mul hm).aestronglyMeasurable
    (.of_forall fun l => areaFactor_norm hB hR hR₀ μ P Q l a b)

private theorem areaFactor_sub_norm {β B : ℝ} {R : ℕ → ℝ} (hβ : β≠0) (hB : β^2≤B^2)
    (hR : JetCaps β R) (hR₀ : ∀ j,0≤R j) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    (l a b c : ℝ) :
    ‖parisiCDF μ l*kernelSampleProduct β μ P Q l a c-parisiCDF μ l*kernelSampleProduct β μ P Q l a b‖≤
      kernelSampleCap B R P*kernelSampleRate B R Q*|c-b| := by
  rw [←mul_sub,norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ l)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ l)).trans
    (kernelSampleProduct_end_common hβ hB hR hR₀ μ P Q l a b c)

theorem kernelSlopeArea_start_common {β B : ℝ} {R : ℕ → ℝ} (hβ : β≠0) (hB : β^2≤B^2)
    (hR : JetCaps β R) (hR₀ : ∀ j,0≤R j) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    {a b c : ℝ} (ha : 0≤a) (hab : a≤b) (hb : b≤1) :
    ‖kernelSlopeArea β μ P Q b c-kernelSlopeArea β μ P Q a c‖≤
      (kernelSampleCap B R P*kernelSampleRate B R Q+kernelSampleCap B R P*kernelSampleCap B R Q)*(b-a) := by
  let F (t l : ℝ) := parisiCDF μ l*kernelSampleProduct β μ P Q l c t
  let C := kernelSampleCap B R P*kernelSampleCap B R Q
  let K := kernelSampleCap B R P*kernelSampleRate B R Q
  have hI (t u v : ℝ) : IntervalIntegrable (F t) volume u v := intervalIntegrable_kernelArea hβ hB hR hR₀ μ P Q c t u v
  have hδ := sub_nonneg.mpr hab
  have hdiff (l : ℝ) : ‖F b l-F a l‖≤K*(b-a) := by
    simpa only [F,K,abs_of_nonneg hδ] using areaFactor_sub_norm hβ hB hR hR₀ μ P Q l c a b
  have hI₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := a) (C := K*(b-a))
    (fun l _ => hdiff l)
  have hI₂ := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C)
    (fun l _ => areaFactor_norm hB hR hR₀ μ P Q l c b)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hI b 0 a) (hI b a b)
  have he : kernelSlopeArea β μ P Q b c-kernelSlopeArea β μ P Q a c=
      (∫ l in (0:ℝ)..a,F b l-F a l)+(∫ l in a..b,F b l) := by
    unfold kernelSlopeArea
    rw [intervalIntegral.integral_sub (hI b 0 a) (hI a 0 a)]
    change (∫ l in (0:ℝ)..b,F b l)-(∫ l in (0:ℝ)..a,F a l)=_
    linarith only [hsplit]
  rw [he]
  rw [sub_zero,abs_of_nonneg ha] at hI₁
  rw [abs_of_nonneg hδ] at hI₂
  have hK : 0≤K := mul_nonneg (kernelSampleCap_nonneg B hR₀ P) (kernelSampleRate_nonneg B hR₀ Q)
  exact ((norm_add_le _ _).trans (add_le_add (hI₁.trans (mul_le_of_le_one_right
    (mul_nonneg hK hδ) (hab.trans hb))) hI₂)).trans_eq (by unfold C K; ring)

theorem kernelSlopeArea_end_common {β B : ℝ} {R : ℕ → ℝ} (hβ : β≠0) (hB : β^2≤B^2)
    (hR : JetCaps β R) (hR₀ : ∀ j,0≤R j) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    {a b c : ℝ} (ha : a∈Icc (0:ℝ) 1) :
    ‖kernelSlopeArea β μ P Q a c-kernelSlopeArea β μ P Q a b‖≤
      kernelSampleCap B R Q*kernelSampleRate B R P*|c-b| := by
  let F (t l : ℝ) := parisiCDF μ l*kernelSampleProduct β μ P Q l t a
  let K := kernelSampleCap B R Q*kernelSampleRate B R P
  have hI (t : ℝ) : IntervalIntegrable (F t) volume 0 a := intervalIntegrable_kernelArea hβ hB hR hR₀ μ P Q t a 0 a
  change ‖(∫ l in (0:ℝ)..a,F c l)-(∫ l in (0:ℝ)..a,F b l)‖≤_
  rw [←intervalIntegral.integral_sub (hI c) (hI b)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K*|c-b|) (fun l _ => ?_)).trans ?_
  · unfold F
    rw [kernelSampleProduct_symm β μ P Q l c a,kernelSampleProduct_symm β μ P Q l b a]
    exact areaFactor_sub_norm hβ hB hR hR₀ μ Q P l a b c
  · rw [sub_zero,abs_of_nonneg ha.1]
    have hK : 0≤K := mul_nonneg (kernelSampleCap_nonneg B hR₀ Q) (kernelSampleRate_nonneg B hR₀ P)
    exact mul_le_of_le_one_right (mul_nonneg hK (abs_nonneg _)) ha.2

end
end SKSharp.Scalar
