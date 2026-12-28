module
public import SKUpper.Assemblies.II.RestartNativeFreshConditional
public import QuantitativeFollowup.FollowupCavityThreeEndpointKernel
public import StochasticCalculus.ItoMaximal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup StochasticCalculus
open SpinGlass SpinGlass.Targets
open scoped NNReal ENNReal Topology

namespace SKUpper

set_option maxHeartbeats 900000

theorem finiteNativeElapsed_mono (a : Level) :
    Monotone (fun q : Level => ((q:ℝ)-(a:ℝ)).toNNReal) :=
  fun q r h => Real.toNNReal_le_toNNReal (sub_le_sub_right (show (q : ℝ) ≤ (r : ℝ) from h) _)

def finiteNativeElapsedFiltration (n : ℕ) (a : Level) :
    Filtration Level (inferInstance : MeasurableSpace (VectorDisorderBrownianSample n)) :=
  monotoneReindexFiltration (vectorBrownianFiltration n) (fun q => ((q:ℝ)-(a:ℝ)).toNNReal)
    (finiteNativeElapsed_mono a)

def nativeRestartSpinPrediction {n : ℕ} (μ : Paper.ParisiMeasure)
    (β t : ℝ) (ht : t ≤ 1) (a : Level) (p : Couplings n × ℝ) (x : Field n)
    (d : Configuration n → ℝ) (q : Level) (w : VectorDisorderBrownianSample n) : ℝ :=
  ∫ σ, d σ ∂cavityVectorEndpointSpinKernel μ β t ht q
    (p,vectorRestartState μ β t ht a p x ((q:ℝ)-(a:ℝ)).toNNReal w)

theorem cavityVectorEndpointSpinKernel_mean_eq_fresh {n : ℕ} (μ : Paper.ParisiMeasure)
    (β t : ℝ) (ht : t ≤ 1) (q : Level) (p : Couplings n × ℝ) (y : Field n)
    (d : Configuration n → ℝ) :
    (∫ σ, d σ ∂cavityVectorEndpointSpinKernel μ β t ht q (p,y)) =
      ∫ w, terminalMean (vectorTerminalExponent n β t p
        (vectorRestartState μ β t ht q p y (vectorRestartHorizon q) w)) d
        ∂vectorDisorderBrownianMeasure n := by
  rw [cavityVectorEndpointSpinKernel_mean]
  let f (y : Field n) := terminalMean (vectorTerminalExponent n β t p y) d
  have hArg : Continuous (fun y : Field n => (p,y)) := continuous_const.prodMk continuous_id
  have hf : Measurable f := ((continuous_vectorTerminalMean_joint β t d).comp hArg).measurable
  let R := vectorRestartHorizon q
  have hR : (R:ℝ) = 1-(q:ℝ) := Real.coe_toNNReal _ (sub_nonneg.mpr q.property.2)
  have h := integral_vectorNoiseRestartStatePath_eq_fresh (vectorMeasureDriftData μ β t ht)
    (Real.sqrt ((1-t)*β^2)) q p y R le_rfl f hf
  rw [hR] at h
  exact h

theorem nativeRestartSpinPrediction_martingale {n : ℕ} (μ : Paper.ParisiMeasure)
    (β t : ℝ) (ht : t ≤ 1) (a : Level) (p : Couplings n × ℝ) (x : Field n)
    (d : Configuration n → ℝ) (B : ℝ) (hB : ∀ σ, ‖d σ‖ ≤ B) :
    let M (q : Level) := nativeRestartSpinPrediction μ β t ht a p x d (max a q)
    Martingale M (finiteNativeElapsedFiltration n a) (vectorDisorderBrownianMeasure n) ∧
      ∀ q, MemLp (M q) 2 (vectorDisorderBrownianMeasure n) := by
  let F := finiteNativeElapsedFiltration n a
  let P := vectorDisorderBrownianMeasure n
  let τ (q : Level) := ((q:ℝ)-(a:ℝ)).toNNReal
  let M (q : Level) := nativeRestartSpinPrediction μ β t ht a p x d (max a q)
  let X := vectorRestartState μ β t ht a p x
  let f (y : Field n) := terminalMean (vectorTerminalExponent n β t p y) d
  have hArg : Continuous (fun y : Field n => (p,y)) := continuous_const.prodMk continuous_id
  have hf : Measurable f := ((continuous_vectorTerminalMean_joint β t d).comp hArg).measurable
  have hfb (y : Field n) : ‖f y‖ ≤ B :=
    terminalMean_bound _ d B (fun σ => by simpa only [Real.norm_eq_abs] using hB σ)
  have hTime (q : Level) : τ (max a q) = τ q := by
    rcases le_total a q with h | h
    · rw [max_eq_right h]
    · have h' : (q:ℝ)-(a:ℝ) ≤ 0 := sub_nonpos.mpr h
      simp [τ,max_eq_left h,Real.toNNReal_eq_zero.mpr h']
  have hM (q : Level) : StronglyMeasurable[F q] (M q) := by
    have hx := (stronglyAdapted_vectorRestartState μ β t ht a p x (τ (max a q))).measurable
    change StronglyMeasurable[vectorBrownianFiltration n (τ q)] (M q)
    rw [← hTime q]
    have hK := (measurable_of_finite d).stronglyMeasurable.integral_kernel
      (κ := cavityVectorEndpointSpinKernel μ β t ht (max a q))
    exact (hK.measurable.comp (measurable_const.prodMk hx)).stronglyMeasurable
  have hMb (q : Level) (w : VectorDisorderBrownianSample n) : ‖M q w‖ ≤ B := by
    unfold M nativeRestartSpinPrediction
    simpa only [probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := cavityVectorEndpointSpinKernel μ β t ht (max a q)
        (p, X (τ (max a q)) w)) (.of_forall hB)
  have hM₂ (q : Level) : MemLp (M q) 2 P :=
    (memLp_const B).mono' ((hM q).mono (F.le q)).aestronglyMeasurable (.of_forall (hMb q))
  have hfInt : Integrable (fun w => f (X (τ 1) w)) P := by
    have hXm := ((stronglyAdapted_vectorRestartState μ β t ht a p x (τ 1)).mono
      ((vectorBrownianFiltration n).le _)).measurable
    exact Integrable.of_bound (hf.comp hXm).aestronglyMeasurable B (.of_forall fun w => hfb _)
  have hcond (q : Level) : P[(fun w => f (X (τ 1) w)) | F q] =ᵐ[P] M q := by
    have ha : a ≤ max a q := le_max_left _ _
    have hq : max a q ≤ (1 : Level) := le_top
    have h := condExp_vectorRestartState_later μ β t ht p x ha hq hf B hfb
    dsimp only at h
    have he : (((1 : Level):ℝ) - ((max a q : Level):ℝ)).toNNReal =
        vectorRestartHorizon (max a q) := rfl
    rw [he] at h
    change P[(fun w => f (X (τ 1) w)) | vectorBrownianFiltration n (τ q)] =ᵐ[P] M q
    rw [← hTime q]
    refine h.trans (.of_forall fun w => ?_)
    exact (cavityVectorEndpointSpinKernel_mean_eq_fresh μ β t ht (max a q) p
      (X (τ (max a q)) w) d).symm
  exact ⟨(martingale_condExp (fun w => f (X (τ 1) w)) F P).congr hM hcond,hM₂⟩

end SKUpper
