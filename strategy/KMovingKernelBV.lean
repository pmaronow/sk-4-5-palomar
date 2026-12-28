module
public import KKernelSlopeLip
public import KKernelJump

@[expose] public section

open MeasureTheory Set Paper FRSB QuantitativePaper

namespace SKSharp.Scalar
noncomputable section

private theorem kernelSlopeArea_bound (β : ℝ) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    (a b c : ℝ) :
    ‖∫ l in (0:ℝ)..(kernelLevel a:ℝ), parisiCDF μ l*kernelSampleProduct β μ P Q l b c‖ ≤
      kernelBound β P*kernelBound β Q := by
  let K := kernelBound β P*kernelBound β Q
  have hK : 0 ≤ K := mul_nonneg (kernelBound_nonneg β P) (kernelBound_nonneg β Q)
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := (kernelLevel a:ℝ))
    (f := fun l => parisiCDF μ l*kernelSampleProduct β μ P Q l b c) (C := K) (fun l _ => by
      rw [norm_mul,Real.norm_of_nonneg (parisiCDF_nonneg μ l)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (parisiCDF_le_one μ l)).trans (kernelSampleProduct_bound β μ P Q l b c))
  rw [sub_zero,abs_of_nonneg (kernelLevel a).property.1] at h
  exact h.trans (mul_le_of_le_one_right hK (kernelLevel a).property.2)

theorem covarianceKernelStartSlope_bound (β : ℝ) (μ : Paper.ParisiMeasure) (x z : ℝ) :
    ‖covarianceKernelStartSlope β μ (x,z)‖ ≤
      β^4*conditionalHessianBound β gradientSquare+(β^6/2)*(kernelBound β gradientSquare*kernelBound β hessianSquare) := by
  unfold covarianceKernelStartSlope
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ β^4),Real.norm_of_nonneg (by positivity : 0 ≤ β^6/2)]
  exact add_le_add (mul_le_mul_of_nonneg_left (kernelHessianResponse_bound β μ x z) (by positivity))
    (mul_le_mul_of_nonneg_left (kernelSlopeArea_bound β μ gradientSquare hessianSquare x z x) (by positivity))

theorem covarianceKernelEndSlope_bound (β : ℝ) (μ : Paper.ParisiMeasure) (x z : ℝ) :
    ‖covarianceKernelEndSlope β μ (x,z)‖ ≤
      β^4*kernelBound β hessianSquare+(β^6/2)*(kernelBound β gradientSquare*kernelBound β hessianSquare) := by
  have h₁ : ‖kernelSampleMagnetization β μ hessianSquare x z‖ ≤ kernelBound β hessianSquare := by
    unfold kernelSampleMagnetization
    have hM (ω : Paper.BrownianSample) : ‖M β μ (kernelLevel x) ω‖ ≤ 1 := by
      rw [M,jetProcess,parisiSpatialJet_one]
      exact norm_parisiGradient_le_one β μ _
    simpa only [one_mul,kernelBound] using productExpectation_bound (B := kernelBound β hessianSquare) zero_le_one hM (kernelSample_bound β μ hessianSquare x z)
  unfold covarianceKernelEndSlope
  refine (norm_add_le _ _).trans ?_
  simp only [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ β^4),Real.norm_of_nonneg (by positivity : 0 ≤ β^6/2)]
  exact add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left (kernelSlopeArea_bound β μ gradientSquare hessianSquare x x z) (by positivity))

def movingKernelSlope (β : ℝ) (μ : Paper.ParisiMeasure) (x z : ℝ) : ℝ :=
  if x ≤ z then covarianceKernelStartSlope β μ (x,z) else covarianceKernelEndSlope β μ (z,x)

def movingKernelStep (β : ℝ) (μ : Paper.ParisiMeasure) (x : ℝ) : ℝ :=
  covarianceKernelStartSlope β μ (x,x)-covarianceKernelEndSlope β μ (x,x)

def movingKernelSlopeSmooth (β : ℝ) (μ : Paper.ParisiMeasure) (x z : ℝ) : ℝ :=
  if x ≤ z then covarianceKernelStartSlope β μ (x,z)-movingKernelStep β μ x
    else covarianceKernelEndSlope β μ (z,x)

theorem movingKernelSlope_eq_smooth_add_step (β : ℝ) (μ : Paper.ParisiMeasure) (x z : ℝ) :
    movingKernelSlope β μ x z =
      movingKernelSlopeSmooth β μ x z+(if x ≤ z then movingKernelStep β μ x else 0) := by
  unfold movingKernelSlope movingKernelSlopeSmooth
  split <;> ring

theorem movingKernelSlope_bounds (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Paper.ParisiMeasure) (x z : ℝ),
      ‖movingKernelSlope β μ x z‖ ≤ C ∧ ‖movingKernelStep β μ x‖ ≤ 2*C := by
  let M := β^4*conditionalHessianBound β gradientSquare+(β^6/2)*(kernelBound β gradientSquare*kernelBound β hessianSquare)
  let N := β^4*kernelBound β hessianSquare+(β^6/2)*(kernelBound β gradientSquare*kernelBound β hessianSquare)
  let C := max M N
  have hC : 0 ≤ C := (norm_nonneg _).trans ((covarianceKernelStartSlope_bound β (diracOverlap 0 (by norm_num)) 0 0).trans
    (le_max_left M N))
  refine ⟨C,hC,?_⟩
  intro μ x z
  constructor
  · unfold movingKernelSlope
    split
    · exact (covarianceKernelStartSlope_bound β μ x z).trans (le_max_left M N)
    · exact (covarianceKernelEndSlope_bound β μ z x).trans (le_max_right M N)
  · unfold movingKernelStep
    exact (norm_sub_le _ _).trans ((add_le_add ((covarianceKernelStartSlope_bound β μ x x).trans (le_max_left M N))
      ((covarianceKernelEndSlope_bound β μ x x).trans (le_max_right M N))).trans_eq (by ring))

theorem movingKernelSlopeSmooth_lip (β : ℝ) (hβ : β ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Paper.ParisiMeasure) {x z z' : ℝ},
      x ∈ Icc (0:ℝ) 1 → z ∈ Icc (0:ℝ) 1 → z' ∈ Icc (0:ℝ) 1 → z ≤ z' →
      ‖movingKernelSlopeSmooth β μ x z'-movingKernelSlopeSmooth β μ x z‖ ≤ C*(z'-z) := by
  obtain ⟨A,hA,hLeft⟩ := covarianceKernelEndSlope_start_lip β hβ
  obtain ⟨B,hB,hRight⟩ := covarianceKernelStartSlope_end_lip β hβ
  let C := max A B
  refine ⟨C,hA.trans (le_max_left _ _),?_⟩
  intro μ x z z' hx hz hz' hzz
  have hL (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hbx : b ≤ x) :
      ‖covarianceKernelEndSlope β μ (b,x)-covarianceKernelEndSlope β μ (a,x)‖ ≤ C*(b-a) :=
    (hLeft μ ha hab hbx hx.2).trans (mul_le_mul_of_nonneg_right (le_max_left A B) (sub_nonneg.mpr hab))
  have hR (a b : ℝ) (hxa : x ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
      ‖covarianceKernelStartSlope β μ (x,b)-covarianceKernelStartSlope β μ (x,a)‖ ≤ C*(b-a) :=
    (hRight μ hx.1 hxa hab hb).trans (mul_le_mul_of_nonneg_right (le_max_right A B) (sub_nonneg.mpr hab))
  by_cases h : x ≤ z
  · simp only [movingKernelSlopeSmooth,ite_eq_left h,ite_eq_left (h.trans hzz),sub_sub_sub_cancel_right]
    exact hR z z' h hzz hz'.2
  · by_cases h' : x ≤ z'
    · simp only [movingKernelSlopeSmooth,ite_eq_right h,ite_eq_left h',movingKernelStep]
      have he : covarianceKernelStartSlope β μ (x,z')-
          (covarianceKernelStartSlope β μ (x,x)-covarianceKernelEndSlope β μ (x,x))-
            covarianceKernelEndSlope β μ (z,x) =
          (covarianceKernelStartSlope β μ (x,z')-covarianceKernelStartSlope β μ (x,x))+
            (covarianceKernelEndSlope β μ (x,x)-covarianceKernelEndSlope β μ (z,x)) := by ring
      rw [he]
      exact ((norm_add_le _ _).trans (add_le_add (hR x z' le_rfl h' hz'.2)
        (hL z x hz.1 (le_of_not_ge h) le_rfl))).trans_eq (by ring)
    · simp only [movingKernelSlopeSmooth,ite_eq_right h,ite_eq_right h']
      exact hL z z' hz.1 hzz (le_of_not_ge h')

end
end SKSharp.Scalar
