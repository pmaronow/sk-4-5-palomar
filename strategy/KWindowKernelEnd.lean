module
public import KConditionalEndRates
public import KKernelSlopeLip

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

open SKSharp.Thermal

set_option backward.isDefEq.respectTransparency false

def kernelSampleCap (B : ℝ) (R : ℕ → ℝ) (P : MomentPolynomial) : ℝ :=
  jetPrice R (polynomialSpatialDerivative P)*Real.exp (B^2)

def kernelSampleRate (B : ℝ) (R : ℕ → ℝ) (P : MomentPolynomial) : ℝ :=
  B^2*(kernelSampleCap B R (momentDrift0 P)+kernelSampleCap B R (momentDrift1 P))

theorem kernelSampleCap_nonneg (B : ℝ) {R : ℕ → ℝ} (hR : ∀ j,0≤R j) (P : MomentPolynomial) :
    0≤kernelSampleCap B R P := mul_nonneg (jetPrice_nonneg _ hR) (Real.exp_pos _).le

theorem kernelSampleRate_nonneg (B : ℝ) {R : ℕ → ℝ} (hR : ∀ j,0≤R j) (P : MomentPolynomial) :
    0≤kernelSampleRate B R P :=
  mul_nonneg (sq_nonneg _) (add_nonneg (kernelSampleCap_nonneg B hR _) (kernelSampleCap_nonneg B hR _))

theorem kernelSample_cap_common {β B : ℝ} {R : ℕ → ℝ} (hB : β^2≤B^2) (hR : JetCaps β R)
    (μ : Paper.ParisiMeasure) (P : MomentPolynomial) (l z : ℝ) (ω : Paper.BrownianSample) :
    ‖kernelSample β μ P l z ω‖≤kernelSampleCap B R P :=
  conditionalDerivative_common hR hB μ P _ _ _

theorem kernelSample_end_lip_common {β B : ℝ} {R : ℕ → ℝ} (hβ : β≠0) (hB : β^2≤B^2)
    (hR : JetCaps β R) (hR₀ : ∀ j,0≤R j) (μ : Paper.ParisiMeasure) (P : MomentPolynomial)
    (l : ℝ) (ω : Paper.BrownianSample) :
    LipschitzWith (kernelSampleRate B R P).toNNReal (fun z => kernelSample β μ P l z ω) := by
  have hC := kernelSampleRate_nonneg B hR₀ P
  let a := kernelLevel l
  let V := optimalStateReal β μ ω a
  let F (z : ℝ) := max a (kernelLevel z)
  have hφ : LipschitzWith 1 (fun q : ℝ => (kernelLevel q:ℝ)) := by
    apply LipschitzWith.of_dist_le_mul
    intro q r
    exact (LipschitzWith.projIcc (zero_le_one : (0:ℝ)≤1)).dist_le_mul q r
  have hM : LipschitzWith 1 F := by
    have h : LipschitzWith 1 (fun q => (max a (kernelLevel q):ℝ)) := by
      simpa only [max_eq_right (zero_le_one : (0:ℝ≥0)≤1)] using (LipschitzWith.const (a:ℝ)).max hφ
    exact LipschitzWith.of_dist_le_mul fun q r => h.dist_le_mul q r
  have hp : Monotone F := (monotone_const.max (monotone_projIcc (a := (0:ℝ)) (b := 1) zero_le_one))
  have hMain (q r : ℝ) (hqr : q≤r) :
      ‖kernelSample β μ P l r ω-kernelSample β μ P l q ω‖≤kernelSampleRate B R P*(r-q) := by
    have he₁ : F q≤F r := hp hqr
    have h := conditionalDerivative_increment_common hR hβ hB μ P a (F q) (F r) (le_max_left _ _) he₁ V
    have hSpan := hM.dist_le_mul r q
    change dist (F r) (F q)≤(1:ℝ≥0)*dist r q at hSpan
    rw [NNReal.coe_one,one_mul,show dist (F r) (F q)=|(F r:ℝ)-F q| from Real.dist_eq _ _,
      Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (show (F q:ℝ)≤(F r:ℝ) from he₁)),
      abs_of_nonneg (sub_nonneg.mpr hqr)] at hSpan
    exact h.trans (mul_le_mul_of_nonneg_left hSpan hC)
  apply LipschitzWith.of_dist_le_mul
  intro q r
  rw [Real.coe_toNNReal _ hC]
  rcases le_total r q with h|h
  · rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hMain r q h
  · rw [dist_comm (kernelSample β μ P l q ω),dist_comm q r,
      dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hMain q r h

theorem kernelSampleProduct_end_common {β B : ℝ} {R : ℕ → ℝ} (hβ : β≠0) (hB : β^2≤B^2)
    (hR : JetCaps β R) (hR₀ : ∀ j,0≤R j) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    (l a b c : ℝ) :
    ‖kernelSampleProduct β μ P Q l a c-kernelSampleProduct β μ P Q l a b‖≤
      kernelSampleCap B R P*kernelSampleRate B R Q*|c-b| := by
  let f := kernelSample β μ P l a
  let G (z : ℝ) (ω : Paper.BrownianSample) := f ω*kernelSample β μ Q l z ω
  let C := kernelSampleCap B R P
  let K := kernelSampleRate B R Q
  have hC := kernelSampleCap_nonneg B hR₀ P
  have hK := kernelSampleRate_nonneg B hR₀ Q
  have hi (z : ℝ) : Integrable (G z) canonicalBrownianMeasure := by
    refine (integrable_const (C*kernelSampleCap B R Q)).mono'
      (((measurable_kernelSample β hβ μ P l a).mul (measurable_kernelSample β hβ μ Q l z)).aestronglyMeasurable)
      (.of_forall fun ω => ?_)
    rw [show G z ω=f ω*kernelSample β μ Q l z ω from rfl,norm_mul]
    exact mul_le_mul (kernelSample_cap_common hB hR μ P l a ω) (kernelSample_cap_common hB hR μ Q l z ω)
      (norm_nonneg _) hC
  change ‖(∫ ω,G c ω ∂canonicalBrownianMeasure)-(∫ ω,G b ω ∂canonicalBrownianMeasure)‖≤_
  rw [←integral_sub (hi c) (hi b)]
  simpa only [probReal_univ,mul_one] using norm_integral_le_of_norm_le_const (μ := canonicalBrownianMeasure)
    (C := C*K*|c-b|) (.of_forall fun ω => by
      change ‖f ω*kernelSample β μ Q l c ω-f ω*kernelSample β μ Q l b ω‖≤_
      rw [←mul_sub,norm_mul,show C*K*|c-b|=C*(K*|c-b|) by ring]
      have h := (kernelSample_end_lip_common hβ hB hR hR₀ μ Q l ω).dist_le_mul c b
      rw [dist_eq_norm,Real.dist_eq,Real.coe_toNNReal _ hK] at h
      exact mul_le_mul (kernelSample_cap_common hB hR μ P l a ω) h (norm_nonneg _) hC)

end
end SKSharp.Scalar
