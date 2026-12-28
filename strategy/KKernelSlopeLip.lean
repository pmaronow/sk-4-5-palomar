module
public import KKernelLocalLip
public import KKernelRegularity

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

def kernelSlopeArea (β : ℝ) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial) (a b : ℝ) : ℝ :=
  ∫ l in (0:ℝ)..a, parisiCDF μ l*kernelSampleProduct β μ P Q l b a

private theorem scalar_area_bound (β : ℝ) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    (l a b : ℝ) :
    ‖parisiCDF μ l*kernelSampleProduct β μ P Q l a b‖ ≤ kernelBound β P*kernelBound β Q := by
  rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ l)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ l)).trans
    (kernelSampleProduct_bound β μ P Q l a b)

private theorem scalar_area_integrable (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (P Q : MomentPolynomial) (a b c d : ℝ) :
    IntervalIntegrable (fun l => parisiCDF μ l*kernelSampleProduct β μ P Q l a b) volume c d := by
  have harg : Continuous (fun l : ℝ => (l,a,b)) := by fun_prop
  have hm : Measurable (fun l => kernelSampleProduct β μ P Q l a b) := by
    simpa only [Function.comp_def] using ((continuous_kernelSampleProduct β hβ μ P Q).comp harg).measurable
  exact (intervalIntegrable_const (c := kernelBound β P*kernelBound β Q)).mono_fun'
    ((parisiCDF_measurable μ).mul hm).aestronglyMeasurable (.of_forall fun l => scalar_area_bound β μ P Q l a b)

theorem kernelSlopeArea_start_lip (β : ℝ) (hβ : β ≠ 0) (P Q : MomentPolynomial) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : Paper.ParisiMeasure) {a b c : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      ‖kernelSlopeArea β μ P Q b c-kernelSlopeArea β μ P Q a c‖ ≤ K*(b-a) := by
  obtain ⟨K,hK⟩ := kernelSampleProduct_end_lip β hβ P Q
  let C := kernelBound β P*kernelBound β Q
  have hC : 0 ≤ C := mul_nonneg (kernelBound_nonneg _ _) (kernelBound_nonneg _ _)
  refine ⟨(K:ℝ)+C,add_nonneg K.coe_nonneg hC,?_⟩
  intro μ a b c ha hab hb
  let F (t l : ℝ) := parisiCDF μ l*kernelSampleProduct β μ P Q l c t
  have hI (t u v : ℝ) : IntervalIntegrable (F t) volume u v := scalar_area_integrable β hβ μ P Q c t u v
  have hdiff (l : ℝ) : ‖F b l-F a l‖ ≤ (K:ℝ)*(b-a) := by
    unfold F
    rw [←mul_sub,norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ l)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ l)).trans ?_
    simpa only [dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hab)] using (hK μ l c).dist_le_mul b a
  have hI₁ := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := a) (C := (K:ℝ)*(b-a))
    (fun l _ => hdiff l)
  have hI₂ := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := C)
    (fun l _ => scalar_area_bound β μ P Q l c b)
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hI b 0 a) (hI b a b)
  have he : kernelSlopeArea β μ P Q b c-kernelSlopeArea β μ P Q a c =
      (∫ l in (0:ℝ)..a,F b l-F a l)+(∫ l in a..b,F b l) := by
    unfold kernelSlopeArea
    rw [intervalIntegral.integral_sub (hI b 0 a) (hI a 0 a)]
    change (∫ l in (0:ℝ)..b,F b l)-(∫ l in (0:ℝ)..a,F a l) = _
    linarith only [hsplit]
  rw [he]
  have hδ := sub_nonneg.mpr hab
  rw [sub_zero,abs_of_nonneg ha] at hI₁
  rw [abs_of_nonneg hδ] at hI₂
  exact ((norm_add_le _ _).trans (add_le_add (hI₁.trans (mul_le_of_le_one_right
    (mul_nonneg K.coe_nonneg hδ) (hab.trans hb))) hI₂)).trans_eq (by ring)

theorem kernelSlopeArea_end_lip (β : ℝ) (hβ : β ≠ 0) (P Q : MomentPolynomial) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : Paper.ParisiMeasure) {a b c : ℝ}, a ∈ Icc (0:ℝ) 1 → b ≤ c →
      ‖kernelSlopeArea β μ P Q a c-kernelSlopeArea β μ P Q a b‖ ≤ K*(c-b) := by
  obtain ⟨K,hK⟩ := kernelSampleProduct_end_lip β hβ Q P
  refine ⟨K,K.coe_nonneg,?_⟩
  intro μ a b c ha hbc
  let F (t l : ℝ) := parisiCDF μ l*kernelSampleProduct β μ P Q l t a
  have hI (t : ℝ) : IntervalIntegrable (F t) volume 0 a := scalar_area_integrable β hβ μ P Q t a 0 a
  change ‖(∫ l in (0:ℝ)..a,F c l)-(∫ l in (0:ℝ)..a,F b l)‖ ≤ _
  rw [←intervalIntegral.integral_sub (hI c) (hI b)]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (K:ℝ)*(c-b)) (fun l _ => ?_)).trans ?_
  · unfold F
    rw [←mul_sub,norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ l),
      kernelSampleProduct_symm β μ P Q l c a,kernelSampleProduct_symm β μ P Q l b a]
    refine (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ l)).trans ?_
    simpa only [dist_eq_norm,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hbc)] using (hK μ l a).dist_le_mul c b
  · rw [sub_zero,abs_of_nonneg ha.1]
    exact mul_le_of_le_one_right (mul_nonneg K.coe_nonneg (sub_nonneg.mpr hbc)) ha.2

private theorem norm_scaled_sum_le {x y r s L M₀ d : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hx : ‖x‖ ≤ L*d) (hy : ‖y‖ ≤ M₀*d) :
    ‖r*x+s*y‖ ≤ (r*L+s*M₀)*d := by
  rw [show (r*L+s*M₀)*d = r*(L*d)+s*(M₀*d) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul,Real.norm_of_nonneg hr]
    exact mul_le_mul_of_nonneg_left hx hr
  · rw [norm_mul,Real.norm_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left hy hs

theorem covarianceKernelStartSlope_start_lip (β : ℝ) (hβ : β ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : Paper.ParisiMeasure) {a b c : ℝ}, 0 ≤ a → a ≤ b → b ≤ c → c ≤ 1 →
      ‖covarianceKernelStartSlope β μ (b,c)-covarianceKernelStartSlope β μ (a,c)‖ ≤ K*(b-a) := by
  obtain ⟨L,hL,hLoc⟩ := kernelHessianResponse_start_lip β hβ
  obtain ⟨M₀,hM,hArea⟩ := kernelSlopeArea_start_lip β hβ gradientSquare hessianSquare
  let K := β^4*L+(β^6/2)*M₀
  refine ⟨K,by unfold K; positivity,?_⟩
  intro μ a b c ha hab hbc hc
  let A : Paper.Overlap := ⟨a,⟨ha,hab.trans (hbc.trans hc)⟩⟩
  let B : Paper.Overlap := ⟨b,⟨ha.trans hab,hbc.trans hc⟩⟩
  let C : Paper.Overlap := ⟨c,⟨ha.trans (hab.trans hbc),hc⟩⟩
  have hα : (kernelLevel a:ℝ) = a := congrArg Subtype.val (projIcc_of_mem zero_le_one A.property)
  have hβ' : (kernelLevel b:ℝ) = b := congrArg Subtype.val (projIcc_of_mem zero_le_one B.property)
  have hx : ‖kernelHessianResponse β μ b c-kernelHessianResponse β μ a c‖ ≤ L*(b-a) :=
    hLoc μ A B C hab hbc
  have hI := hArea μ (c := c) ha hab (hbc.trans hc)
  unfold covarianceKernelStartSlope
  dsimp only
  rw [hα,hβ']
  change ‖β^4*kernelHessianResponse β μ b c+(β^6/2)*kernelSlopeArea β μ gradientSquare hessianSquare b c-
    (β^4*kernelHessianResponse β μ a c+(β^6/2)*kernelSlopeArea β μ gradientSquare hessianSquare a c)‖ ≤ _
  rw [show β^4*kernelHessianResponse β μ b c+(β^6/2)*kernelSlopeArea β μ gradientSquare hessianSquare b c-
      (β^4*kernelHessianResponse β μ a c+(β^6/2)*kernelSlopeArea β μ gradientSquare hessianSquare a c) =
    β^4*(kernelHessianResponse β μ b c-kernelHessianResponse β μ a c)+(β^6/2)*
      (kernelSlopeArea β μ gradientSquare hessianSquare b c-kernelSlopeArea β μ gradientSquare hessianSquare a c) by ring]
  exact norm_scaled_sum_le (by positivity) (by positivity) hx hI

theorem covarianceKernelStartSlope_end_lip (β : ℝ) (hβ : β ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : Paper.ParisiMeasure) {a b c : ℝ}, 0 ≤ a → a ≤ b → b ≤ c → c ≤ 1 →
      ‖covarianceKernelStartSlope β μ (a,c)-covarianceKernelStartSlope β μ (a,b)‖ ≤ K*(c-b) := by
  obtain ⟨M₀,hM,hArea⟩ := kernelSlopeArea_end_lip β hβ gradientSquare hessianSquare
  let L := conditionalHessianEndBound β gradientSquare
  let K := β^4*L+(β^6/2)*M₀
  have hL : 0 ≤ L := conditionalHessianEndBound_nonneg β _
  refine ⟨K,by unfold K; positivity,?_⟩
  intro μ a b c ha hab hbc hc
  let A : Paper.Overlap := ⟨a,⟨ha,hab.trans (hbc.trans hc)⟩⟩
  let B : Paper.Overlap := ⟨b,⟨ha.trans hab,hbc.trans hc⟩⟩
  let C : Paper.Overlap := ⟨c,⟨ha.trans (hab.trans hbc),hc⟩⟩
  have hα : (kernelLevel a:ℝ) = a := congrArg Subtype.val (projIcc_of_mem zero_le_one A.property)
  have hx : ‖kernelHessianResponse β μ a c-kernelHessianResponse β μ a b‖ ≤ L*(c-b) :=
    kernelHessianResponse_end_lip β hβ μ A B C hab hbc
  have hI := hArea μ (a := a) (b := b) (c := c) A.property hbc
  unfold covarianceKernelStartSlope
  dsimp only
  rw [hα]
  change ‖β^4*kernelHessianResponse β μ a c+(β^6/2)*kernelSlopeArea β μ gradientSquare hessianSquare a c-
    (β^4*kernelHessianResponse β μ a b+(β^6/2)*kernelSlopeArea β μ gradientSquare hessianSquare a b)‖ ≤ _
  rw [show β^4*kernelHessianResponse β μ a c+(β^6/2)*kernelSlopeArea β μ gradientSquare hessianSquare a c-
      (β^4*kernelHessianResponse β μ a b+(β^6/2)*kernelSlopeArea β μ gradientSquare hessianSquare a b) =
    β^4*(kernelHessianResponse β μ a c-kernelHessianResponse β μ a b)+(β^6/2)*
      (kernelSlopeArea β μ gradientSquare hessianSquare a c-kernelSlopeArea β μ gradientSquare hessianSquare a b) by ring]
  exact norm_scaled_sum_le (by positivity) (by positivity) hx hI

theorem covarianceKernelEndSlope_start_lip (β : ℝ) (hβ : β ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : Paper.ParisiMeasure) {a b c : ℝ}, 0 ≤ a → a ≤ b → b ≤ c → c ≤ 1 →
      ‖covarianceKernelEndSlope β μ (b,c)-covarianceKernelEndSlope β μ (a,c)‖ ≤ K*(b-a) := by
  obtain ⟨L,hL,hLoc⟩ := kernelSampleMagnetization_start_lip β hβ hessianSquare
  obtain ⟨M₀,hM,hArea⟩ := kernelSlopeArea_start_lip β hβ hessianSquare gradientSquare
  let K := β^4*L+(β^6/2)*M₀
  refine ⟨K,by unfold K; positivity,?_⟩
  intro μ a b c ha hab hbc hc
  let A : Paper.Overlap := ⟨a,⟨ha,hab.trans (hbc.trans hc)⟩⟩
  let B : Paper.Overlap := ⟨b,⟨ha.trans hab,hbc.trans hc⟩⟩
  let C : Paper.Overlap := ⟨c,⟨ha.trans (hab.trans hbc),hc⟩⟩
  have hα : (kernelLevel a:ℝ) = a := congrArg Subtype.val (projIcc_of_mem zero_le_one A.property)
  have hβ' : (kernelLevel b:ℝ) = b := congrArg Subtype.val (projIcc_of_mem zero_le_one B.property)
  have hx : ‖kernelSampleMagnetization β μ hessianSquare b c-kernelSampleMagnetization β μ hessianSquare a c‖ ≤ L*(b-a) :=
    hLoc μ A B C hab hbc
  have hI := hArea μ (c := c) ha hab (hbc.trans hc)
  have he (t : ℝ) : (∫ l in (0:ℝ)..t, parisiCDF μ l*kernelSampleProduct β μ gradientSquare hessianSquare l t c) =
      kernelSlopeArea β μ hessianSquare gradientSquare t c := by
    unfold kernelSlopeArea
    apply intervalIntegral.integral_congr
    intro l _
    dsimp only
    rw [kernelSampleProduct_symm β μ gradientSquare hessianSquare l t c]
  unfold covarianceKernelEndSlope
  dsimp only
  rw [hα,hβ',he a,he b]
  rw [show β^4*kernelSampleMagnetization β μ hessianSquare b c+(β^6/2)*kernelSlopeArea β μ hessianSquare gradientSquare b c-
      (β^4*kernelSampleMagnetization β μ hessianSquare a c+(β^6/2)*kernelSlopeArea β μ hessianSquare gradientSquare a c) =
    β^4*(kernelSampleMagnetization β μ hessianSquare b c-kernelSampleMagnetization β μ hessianSquare a c)+(β^6/2)*
      (kernelSlopeArea β μ hessianSquare gradientSquare b c-kernelSlopeArea β μ hessianSquare gradientSquare a c) by ring]
  exact norm_scaled_sum_le (by positivity) (by positivity) hx hI

theorem covarianceKernel_start_increment (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1)
    (hCDF : ∀ t ∈ Ioo a b, ContinuousAt (parisiCDF μ) t) :
    covarianceKernel β μ (b,c)-covarianceKernel β μ (a,c) =
      ∫ t in a..b, covarianceKernelStartSlope β μ (t,c) := by
  have h₁ : Continuous (fun t : ℝ => covarianceKernel β μ (t,c)) := by
    have harg : Continuous (fun t : ℝ => (t,c)) := by fun_prop
    exact (continuous_covarianceKernel β hβ μ).comp harg
  have h₂ : Continuous (fun t : ℝ => covarianceKernelStartSlope β μ (t,c)) := by
    have harg : Continuous (fun t : ℝ => (t,c)) := by fun_prop
    exact (continuous_covarianceKernelStartSlope β hβ μ).comp harg
  symm
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab h₁.continuousOn
    (fun t ht => covarianceKernel_start_deriv β hβ μ ⟨ha.trans_lt ht.1,ht.2.trans_le hbc⟩ hc (hCDF t ht))
    (h₂.intervalIntegrable a b)

theorem covarianceKernel_start_secant (β : ℝ) (hβ : β ≠ 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (μ : Paper.ParisiMeasure) {a b c : ℝ}, 0 ≤ a → a ≤ b → b ≤ c → c ≤ 1 →
      (∀ t ∈ Ioo a b, ContinuousAt (parisiCDF μ) t) →
      ‖covarianceKernel β μ (b,c)-covarianceKernel β μ (a,c)-
        (b-a)*covarianceKernelStartSlope β μ (a,c)‖ ≤ K*(b-a)^2 := by
  obtain ⟨K,hK,hLip⟩ := covarianceKernelStartSlope_start_lip β hβ
  refine ⟨K,hK,?_⟩
  intro μ a b c ha hab hbc hc hCDF
  rw [covarianceKernel_start_increment β hβ μ ha hab hbc hc hCDF,
    ←show (∫ _ in a..b, covarianceKernelStartSlope β μ (a,c)) = (b-a)*covarianceKernelStartSlope β μ (a,c) by
      rw [intervalIntegral.integral_const,smul_eq_mul]]
  have h : Continuous (fun t : ℝ => covarianceKernelStartSlope β μ (t,c)) := by
    have harg : Continuous (fun t : ℝ => (t,c)) := by fun_prop
    exact (continuous_covarianceKernelStartSlope β hβ μ).comp harg
  rw [←intervalIntegral.integral_sub (h.intervalIntegrable a b) intervalIntegrable_const]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := K*(b-a)) (fun t ht => ?_)).trans_eq ?_
  · rw [uIoc_of_le hab] at ht
    exact (hLip μ ha ht.1.le (ht.2.trans hbc) hc).trans
      (mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 _) hK)
  · rw [abs_of_nonneg (sub_nonneg.mpr hab)]
    ring

end
end SKSharp.Scalar
