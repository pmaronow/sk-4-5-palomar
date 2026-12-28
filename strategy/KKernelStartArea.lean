module
public import KKernelJump

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativeFollowup
open scoped NNReal Topology

namespace SKSharp.Scalar
noncomputable section

set_option backward.isDefEq.respectTransparency false

theorem kernelSampleProduct_symm (β : ℝ) (μ : Paper.ParisiMeasure) (P Q : MomentPolynomial)
    (l a b : ℝ) :
    kernelSampleProduct β μ P Q l a b = kernelSampleProduct β μ Q P l b a := by
  unfold kernelSampleProduct productExpectation
  apply integral_congr_ae
  exact .of_forall fun _ => mul_comm _ _

theorem kernelSampleProduct_end_lip (β : ℝ) (hβ : β ≠ 0) (P Q : MomentPolynomial) :
    ∃ L : ℝ≥0, ∀ (μ : Paper.ParisiMeasure) (l a : ℝ),
      LipschitzWith L (fun t => kernelSampleProduct β μ P Q l a t) := by
  obtain ⟨K,hK⟩ := kernelSample_end_lip β hβ Q
  let B := kernelBound β P
  let L := B.toNNReal*K
  have hB : 0 ≤ B := kernelBound_nonneg β P
  refine ⟨L,fun μ l a => LipschitzWith.of_dist_le_mul (fun t u => ?_)⟩
  let F := kernelSample β μ P l a
  let G (t : ℝ) := kernelSample β μ Q l t
  have hI (s : ℝ) : Integrable (fun ω => F ω*G s ω) canonicalBrownianMeasure :=
    (integrable_const (B*kernelBound β Q)).mono'
      ((measurable_kernelSample β hβ μ P l a).mul (measurable_kernelSample β hβ μ Q l s)).aestronglyMeasurable
      (.of_forall fun ω => by
        rw [norm_mul]
        exact mul_le_mul (kernelSample_bound β μ P l a ω) (kernelSample_bound β μ Q l s ω) (norm_nonneg _) hB)
  rw [dist_eq_norm]
  change ‖(∫ ω, F ω*G t ω ∂canonicalBrownianMeasure)-(∫ ω, F ω*G u ω ∂canonicalBrownianMeasure)‖ ≤ _
  rw [←integral_sub (hI t) (hI u)]
  refine (norm_integral_le_of_norm_le_const (C := (L:ℝ)*dist t u) (.of_forall fun ω => ?_)).trans_eq ?_
  · rw [←mul_sub,norm_mul]
    have h := (hK μ l ω).dist_le_mul t u
    rw [dist_eq_norm] at h
    exact (mul_le_mul (kernelSample_bound β μ P l a ω) h (norm_nonneg _) hB).trans_eq
      (by simp only [L,NNReal.coe_mul,Real.coe_toNNReal _ hB]; unfold B kernelBound; ring)
  · rw [probReal_univ,mul_one]

theorem hasDerivAt_kernelSampleProduct_end (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (a : ℝ) {l t : ℝ} (hl : 0 ≤ l) (ht : t ∈ Ioo l 1) :
    HasDerivAt (fun y => kernelSampleProduct β μ gradientSquare gradientSquare l a y)
      (β^2*kernelSampleProduct β μ gradientSquare hessianSquare l a t) t := by
  let U (y : ℝ) := kernelSampleProduct β μ gradientSquare gradientSquare l a y
  let V (y : ℝ) := β^2*kernelSampleProduct β μ gradientSquare hessianSquare l a y
  have hV : Continuous V := by
    have harg : Continuous (fun y : ℝ => (l,a,y)) := by fun_prop
    simpa only [V,Function.comp_def] using ((continuous_kernelSampleProduct β hβ μ _ _).comp harg).const_mul (β^2)
  have hd := (intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable l t)
    hV.aestronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt).const_add (U l)
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds ht] with y hy
  have h := productExpectation_kernelSample_end_increment β hβ μ (kernelSample β μ gradientSquare l a)
    (measurable_kernelSample β hβ μ _ l a) (kernelBound_nonneg β _) (kernelSample_bound β μ _ l a)
    hl le_rfl hy.1.le hy.2.le
  change U y-U l = ∫ t in l..y, V t at h
  change U y = U l+(∫ t in l..y, V t)
  linarith only [h]

set_option maxHeartbeats 500000 in

theorem hasDerivAt_kernelArea_start (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (b : ℝ) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) (hCDF : ContinuousAt (parisiCDF μ) a) :
    HasDerivAt (fun s => ∫ l in (0:ℝ)..s, parisiCDF μ l*
      kernelSampleProduct β μ gradientSquare gradientSquare l b s)
      (β^2*(∫ l in (0:ℝ)..a, parisiCDF μ l*kernelSampleProduct β μ gradientSquare hessianSquare l b a)+
        parisiCDF μ a*kernelSampleProduct β μ gradientSquare gradientSquare a b a) a := by
  let F (s l : ℝ) := parisiCDF μ l*kernelSampleProduct β μ gradientSquare gradientSquare l b s
  let F₁ (l : ℝ) := β^2*(parisiCDF μ l*kernelSampleProduct β μ gradientSquare hessianSquare l b a)
  let ν := volume.restrict (Ioc (0:ℝ) a)
  let B := kernelBound β gradientSquare
  have hA (l : ℝ) : ‖parisiCDF μ l‖ ≤ 1 := by
    rw [Real.norm_of_nonneg (parisiCDF_nonneg μ l)]
    exact parisiCDF_le_one μ l
  have hm (s : ℝ) : Measurable (F s) := by
    have harg : Continuous (fun l : ℝ => (l,b,s)) := by fun_prop
    have hc := ((continuous_kernelSampleProduct β hβ μ gradientSquare gradientSquare).comp harg).measurable
    exact (parisiCDF_measurable μ).mul hc
  have hm₁ : Measurable F₁ := by
    have harg : Continuous (fun l : ℝ => (l,b,a)) := by fun_prop
    have hc := ((continuous_kernelSampleProduct β hβ μ gradientSquare hessianSquare).comp harg).measurable
    exact measurable_const.mul ((parisiCDF_measurable μ).mul hc)
  have hF (s l : ℝ) : ‖F s l‖ ≤ B*B := by
    rw [show F s l = _ from rfl,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA l)).trans (kernelSampleProduct_bound β μ _ _ _ _ _)
  have hi (s l r : ℝ) : IntervalIntegrable (F s) volume l r :=
    (intervalIntegrable_const (c := B*B)).mono_fun' (hm s).aestronglyMeasurable (.of_forall (hF s))
  have hc : ContinuousAt (Function.uncurry F) (a,a) := by
    have harg : Continuous (fun z : ℝ×ℝ => (z.2,b,z.1)) := by fun_prop
    have hh : Continuous (fun z : ℝ×ℝ => kernelSampleProduct β μ gradientSquare gradientSquare z.2 b z.1) := by
      simpa only [Function.comp_def] using (continuous_kernelSampleProduct β hβ μ gradientSquare gradientSquare).comp harg
    exact (hCDF.comp (continuous_snd.continuousAt : ContinuousAt Prod.snd (a,a))).mul hh.continuousAt
  obtain ⟨K,hK⟩ := kernelSampleProduct_end_lip β hβ gradientSquare gradientSquare
  have hfl (l : ℝ) : LipschitzOnWith K (fun s => F s l) univ := by
    apply LipschitzOnWith.of_dist_le_mul
    intro t _ u _
    rw [dist_eq_norm]
    simp only [F,←mul_sub,norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hA l)).trans (by
      simpa only [dist_eq_norm] using (hK μ l b).dist_le_mul t u)
  have hmem : ∀ᵐ l ∂ν, l ∈ Ioo (0:ℝ) a := by
    have hne : ∀ᵐ l ∂ν, l ≠ a := by
      rw [ae_iff]
      simpa only [not_not,Set.ofPred_eq_eq_singleton] using (measure_singleton (μ := ν) a)
    filter_upwards [ae_restrict_mem measurableSet_Ioc,hne] with l hl hn
    exact ⟨hl.1,lt_of_le_of_ne hl.2 hn⟩
  have hder : ∀ᵐ l ∂ν, HasDerivAt (fun s => F s l) (F₁ l) a := by
    filter_upwards [hmem] with l hl
    convert! (hasDerivAt_kernelSampleProduct_end β hβ μ b hl.1.le ⟨hl.2,ha.2⟩).const_mul (parisiCDF μ l) using 1
    unfold F₁
    ring
  have hKnn : Real.nnabs (K:ℝ) = K := by
    rw [Real.nnabs_of_nonneg K.coe_nonneg,Real.toNNReal_coe]
  have hD := (hasDerivAt_integral_of_dominated_loc_of_lip (μ := ν) (F := F) (F' := F₁)
    (bound := fun _ => (K:ℝ)) (s := univ) (univ_mem : univ ∈ nhds a)
    (.of_forall fun s => (hm s).aestronglyMeasurable) ((hi a 0 a).1)
    hm₁.aestronglyMeasurable (.of_forall fun l => hKnn.symm ▸ hfl l) (integrable_const _) hder).2
  have hem (s : ℝ) : (∫ l in (0:ℝ)..a, F s l) = ∫ l, F s l ∂ν := intervalIntegral.integral_of_le ha.1.le
  have hd' : HasDerivAt (fun t => ∫ l in (0:ℝ)..a, F t l) (∫ l, F₁ l ∂ν) a := by
    simpa only [hem] using hD
  have hd := hasDerivAt_moving_primitive F a hc hi hd'
  simp only [F₁,integral_const_mul] at hd
  simpa only [F,ν,intervalIntegral.integral_of_le ha.1.le] using hd

end
end SKSharp.Scalar
