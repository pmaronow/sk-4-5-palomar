module
public import KTriangleJumpPrice
public import ShortMixedScalarAtom

@[expose] public section

open MeasureTheory Set Filter Paper FRSB QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp.Scalar
noncomputable section

theorem movingKernelStep_eq_hessianCube (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    {z : ℝ} (hz : z∈Ioo (0:ℝ) 1)
    (hCDF : ∀ r∈Ioo (0:ℝ) 1, ContinuousAt (parisiCDF μ) r) :
    movingKernelStep β μ z=2*β^4*moment β μ (MvPolynomial.X 1 ^ 3) z := by
  let F (t : ℝ) := covarianceKernelStartSlope β μ (t,z)
  have hF : Continuous F := (continuous_covarianceKernelStartSlope β hβ μ).comp (continuous_id.prodMk continuous_const)
  have hD := (intervalIntegral.integral_hasDerivAt_right (hF.intervalIntegrable z z)
    hF.measurable.aestronglyMeasurable.stronglyMeasurableAtFilter hF.continuousAt).const_add
      (covarianceKernel β μ (z,z))
  have h : HasDerivWithinAt (fun t => covarianceKernel β μ (t,z)) (F z) (Icc 0 z) z := by
    refine hD.hasDerivWithinAt.congr (fun x hx => ?_) ?_
    · have he := covarianceKernel_start_increment β hβ μ hx.1 hx.2 le_rfl hz.2.le
        (fun r hr => hCDF r ⟨hx.1.trans_lt hr.1,hr.2.trans hz.2⟩)
      change covarianceKernel β μ (z,z)-covarianceKernel β μ (x,z)=(∫ s in x..z,F s) at he
      change covarianceKernel β μ (x,z)=covarianceKernel β μ (z,z)+(∫ s in z..x,F s)
      rw [intervalIntegral.integral_symm x z]
      linarith only [he]
    · simp
  have hj := (covarianceKernel_diagonal_jump β hβ μ hz (hCDF z hz)).1
  have hU : UniqueDiffWithinAt ℝ (Icc (0:ℝ) z) z := uniqueDiffOn_Icc hz.1 z (right_mem_Icc.mpr hz.1.le)
  have he := (h.derivWithin hU).symm.trans (hj.derivWithin hU)
  unfold movingKernelStep
  change F z-covarianceKernelEndSlope β μ (z,z)=_
  linarith only [he]

theorem norm_hessianCubeMoment_le_one (β : ℝ) (μ : Paper.ParisiMeasure) (z : ℝ) :
    ‖moment β μ (MvPolynomial.X 1 ^ 3) z‖≤1 := by
  have h (ω : Paper.BrownianSample) : ‖momentPolynomialValue β μ (MvPolynomial.X 1 ^ 3) z ω‖≤1 := by
    rw [momentPolynomialValue,map_pow,MvPolynomial.eval_X,norm_pow]
    unfold jetProcess
    rw [show (1:ℕ)+1=2 by decide,parisiSpatialJet_two]
    exact pow_le_one₀ (norm_nonneg _) (norm_parisiHessian_le_one_all β μ _)
  simpa only [moment,probReal_univ,mul_one] using
    norm_integral_le_of_norm_le_const (μ := canonicalBrownianMeasure) (.of_forall h)

theorem movingKernelStep_bound_of_free_noAtom (β : ℝ) (hβ : β≠0) (μ : Paper.ParisiMeasure)
    (s : ℝ) (hs : s∈Icc (0:ℝ) 1) (hμ : μ∈scalarFloor s)
    (hν : ∀ q,parisiFreeMeasure μ s {q}=0) {z : ℝ} (hz : z∈Icc (0:ℝ) 1) :
    ‖movingKernelStep β μ z‖≤2*β^4 := by
  have hCDF (r : ℝ) (hr : r∈Ioo (0:ℝ) 1) : ContinuousAt (parisiCDF μ) r := by
    let q : Paper.Overlap := ⟨r,⟨hr.1.le,hr.2.le⟩⟩
    exact parisiCDF_continuousAt_of_noAtom_at μ q
      (parisiMeasure_noAtom_of_free_noAtom μ s hs hμ q hr.1 (hν q))
  let S : Set ℝ := {r | ‖movingKernelStep β μ r‖≤2*β^4}
  have hS : IsClosed S := isClosed_le ((continuous_movingKernelStep β hβ μ).norm) continuous_const
  have hSub : Ioo (0:ℝ) 1 ⊆ S := by
    intro q hq
    change ‖movingKernelStep β μ q‖≤2*β^4
    rw [movingKernelStep_eq_hessianCube β hβ μ hq hCDF,norm_mul,Real.norm_of_nonneg (by positivity : 0≤2*β^4)]
    exact mul_le_of_le_one_right (by positivity) (norm_hessianCubeMoment_le_one β μ q)
  have hCl := closure_minimal hSub hS
  rw [closure_Ioo (by norm_num : (0:ℝ)≠1)] at hCl
  exact hCl hz

theorem trialKernelJumpWeight_uniform_normalized (D : Trial)
    (hβ : 0<scalarSpeed D) (hClock : Continuous (varianceMap D))
    (mass : VarianceClockMassTransport D) (βMax K k : ℝ)
    (hMax : scalarSpeed D≤βMax^2) (hK : |k|≤K) :
    let C := K*(2*βMax^4)+1
    ∃ w : Level→ℝ, Measurable w ∧ (∀ q,|w q|≤1) ∧ ∀ q,C*w q=trialKernelJumpWeight D k q := by
  intro C
  let β := Real.sqrt (scalarSpeed D)
  let μ := imageProfile D
  have hb : β≠0 := (Real.sqrt_pos.mpr hβ).ne'
  have hβ4 : β^4≤βMax^4 := by
    calc
      β^4 = (scalarSpeed D)^2 := by rw [show β^4=(β^2)^2 by ring,Real.sq_sqrt hβ.le]
      _ ≤ (βMax^2)^2 := pow_le_pow_left₀ hβ.le hMax 2
      _ = βMax^4 := by ring
  have hν (q : Level) : parisiFreeMeasure μ D.s {q}=0 := by
    rw [show μ=imageProfile D from rfl,←mass.2.2.1]
    exact mass.2.2.2.2.2.1 q
  have hC : 0<C := by
    change 0<K*(2*βMax^4)+1
    exact add_pos_of_nonneg_of_pos (mul_nonneg ((abs_nonneg _).trans hK) (by positivity)) zero_lt_one
  let w (q : Level) := trialKernelJumpWeight D k q/C
  have hm : Continuous (trialKernelJumpWeight D k) :=
    continuous_const.mul ((continuous_movingKernelStep β hb μ).comp (continuous_subtype_val.comp hClock))
  refine ⟨w,(hm.div_const _).measurable,fun q => ?_,fun q => ?_⟩
  · rw [show w q=trialKernelJumpWeight D k q/C from rfl,abs_div,abs_of_pos hC,div_le_one hC,
      trialKernelJumpWeight,abs_mul,←Real.norm_eq_abs]
    have hj := movingKernelStep_bound_of_free_noAtom β hb μ D.s
      ⟨D.floorRange.1.le,D.floorRange.2.trans (by norm_num)⟩ mass.2.1 hν (varianceMap D q).property
    have hJ : ‖movingKernelStep β μ (varianceMap D q)‖≤2*βMax^4 :=
      hj.trans (mul_le_mul_of_nonneg_left hβ4 (by norm_num))
    exact (mul_le_mul hK hJ (norm_nonneg _) ((abs_nonneg _).trans hK)).trans (le_add_of_nonneg_right zero_le_one)
  · dsimp only [w]
    rw [mul_comm,div_mul_cancel₀ _ hC.ne']

end
end SKSharp.Scalar
