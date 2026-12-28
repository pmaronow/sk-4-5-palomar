module
public import QuantitativePaper.VectorTailPosteriorJets
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup
open Set Filter FourPapersCommon SpinGlass SpinGlass.Targets
open scoped InnerProductSpace NNReal Topology ContDiff
namespace SKSharp.Energy
noncomputable section

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
variable {n k : ℕ}

private theorem integral_exp_derivative {E Ω : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace Ω] {P : Measure Ω}
    (L : E → Ω → ℝ) (d : Ω → ℝ)
    (hL : ∀ z, Differentiable ℝ (fun x => L x z))
    (hLm : ∀ x, Measurable (L x))
    (hLd : ∀ x, AEStronglyMeasurable (fun z => fderiv ℝ (L · z) x) P)
    (hdm : Measurable d) {D : ℝ} (hd : ∀ z, |d z| ≤ D)
    (C : ℝ≥0) (hLip : ∀ z, LipschitzWith C (L · z))
    (x : E) (hi : Integrable (fun z => Real.exp (L x z)) P) :
    Integrable (fun z => (Real.exp (L x z)*d z) • fderiv ℝ (L · z) x) P ∧
      HasFDerivAt (fun y => ∫ z, Real.exp (L y z)*d z ∂P)
        (∫ z, (Real.exp (L x z)*d z) • fderiv ℝ (L · z) x ∂P) x := by
  let F := fun y z => Real.exp (L y z)*d z
  let F' := fun y z => F y z • fderiv ℝ (L · z) y
  have hm (y : E) : Measurable (F y) := (hLm y).exp.mul hdm
  have hm' (y : E) : AEStronglyMeasurable (F' y) P :=
    (hm y).aestronglyMeasurable.smul (hLd y)
  have hB (y : E) (z : Ω) : ‖F' y z‖ ≤ D*(C:ℝ)*Real.exp (L y z) := by
    have h := norm_fderiv_le_of_lipschitz ℝ (x₀ := y) (hLip z)
    change ‖(Real.exp (L y z)*d z) • fderiv ℝ (L · z) y‖ ≤ _
    rw [norm_smul,norm_mul,Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_eq_abs (d z)]
    convert mul_le_mul (mul_le_mul_of_nonneg_left (hd z) (Real.exp_pos _).le)
      h (norm_nonneg _) (mul_nonneg (Real.exp_pos _).le ((abs_nonneg _).trans (hd z))) using 1
    ring
  have hfi : Integrable (F x) P := hi.mul_bdd hdm.aestronglyMeasurable
    (.of_forall fun z => by rw [Real.norm_eq_abs]; exact hd z)
  have hfd : Integrable (F' x) P :=
    ((hi.const_mul (D*(C:ℝ))).mono' (hm' x) (.of_forall (hB x)))
  refine ⟨hfd, ?_⟩
  let B := fun z => (D*(C:ℝ)*Real.exp C) * Real.exp (L x z)
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := F') (bound := B)
    (s := Metric.ball x 1) (Metric.ball_mem_nhds x one_pos)
    (.of_forall fun y => (hm y).aestronglyMeasurable) hfi (hm' x) _ (hi.const_mul _) _
  · exact .of_forall fun z y hy => by
      have hl := (hLip z).dist_le_mul y x
      rw [Real.dist_eq] at hl
      have he : Real.exp (L y z) ≤ Real.exp C * Real.exp (L x z) := by
        rw [← Real.exp_add,Real.exp_le_exp]
        have ht := (le_abs_self _).trans (hl.trans
          (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hy).le C.coe_nonneg))
        linarith only [ht]
      have hD : 0 ≤ D := (abs_nonneg _).trans (hd z)
      exact (hB y z).trans ((mul_le_mul_of_nonneg_left he (mul_nonneg hD C.coe_nonneg)).trans_eq
        (by dsimp only [B]; ring))
  · exact .of_forall fun z y _ => by
      have h := (((hL z) y).hasFDerivAt.exp).mul_const (d z)
      convert h using 1
      ext v
      simp only [F',F,smul_apply,smul_eq_mul]
      ring

private theorem logDensity_derivative_measurable (s : RSBScheme k) (β t : ℝ)
    (p : Couplings n × ℝ) (j : ℕ) (x : Field n) :
    AEStronglyMeasurable (fun z : (Fin j → Field n) × Configuration n =>
      fderiv ℝ (fun y => vectorTailPosteriorLogDensity s β t p y j z) x)
      (vectorTailGaussianBase n j) := by
  let : MeasurableSpace (Field n →L[ℝ] ℝ) := borel _
  have : BorelSpace (Field n →L[ℝ] ℝ) := ⟨rfl⟩
  let f := fun z : (Fin j → Field n) × Configuration n =>
    fderiv ℝ (fun y => vectorTailPosteriorLogDensity s β t p y j z) x
  have hCont (σ : Configuration n) : Continuous (fun z : Fin j → Field n => f (z,σ)) := by
    let L := fun z : (Fin j → Field n) × Field n =>
      vectorTailPosteriorLogDensity s β t p z.2 j (z.1,σ)
    have hL : ContDiff ℝ ∞ L := (contDiff_vectorTailPosteriorLogDensity_initial_noise s β t p j σ).comp
      (contDiff_snd.prodMk contDiff_fst)
    let I := ContinuousLinearMap.inr ℝ (Fin j → Field n) (Field n)
    have hDer (z : Fin j → Field n) :
        f (z,σ) = (fderiv ℝ L (z,x)).comp I := by
      have hZ : HasFDerivAt (fun u : Field n => (z,u)) I x :=
        (hasFDerivAt_const z x).prodMk (hasFDerivAt_id x)
      exact (((hL.differentiable (by simp) (z,x)).hasFDerivAt).comp x hZ).fderiv
    simp_rw [hDer]
    exact ((hL.continuous_fderiv (by simp)).comp
      (continuous_id.prodMk continuous_const)).clm_comp continuous_const
  have hM : Measurable f := measurable_from_prod_countable_left fun σ => (hCont σ).measurable
  have hs : TopologicalSpace.IsSeparable (⋃ σ : Configuration n, range (fun z : Fin j → Field n => f (z,σ))) :=
    .iUnion fun σ => TopologicalSpace.isSeparable_range (hCont σ)
  apply StronglyMeasurable.aestronglyMeasurable
  apply stronglyMeasurable_iff_measurable_separable.mpr
  refine ⟨hM,hs.mono ?_⟩
  rintro _ ⟨⟨z,σ⟩,rfl⟩
  exact mem_iUnion.mpr ⟨σ,mem_range.mpr ⟨z,rfl⟩⟩

theorem terminalObservable_spatial_fderiv (s : RSBScheme k) (β t : ℝ)
    (p : Couplings n × ℝ) (j : ℕ) (hj : j ≤ k+2) (d : Configuration n → ℝ)
    (x v : Field n) :
    fderiv ℝ (vectorConditionalMean s β t p (fun _ => 0) d j 0) x v =
      ∫ z, Real.exp (vectorTailPosteriorLogDensity s β t p x j z) * d z.2 *
        fderiv ℝ (fun y => vectorTailPosteriorLogDensity s β t p y j z) x v
        ∂vectorTailGaussianBase n j := by
  let L := fun y z => vectorTailPosteriorLogDensity s β t p y j z
  let D := ∑ σ : Configuration n, |d σ|
  have hd (z : (Fin j → Field n) × Configuration n) : |d z.2| ≤ D :=
    Finset.single_le_sum (fun σ _ => abs_nonneg (d σ)) (Finset.mem_univ z.2)
  have hs (z : (Fin j → Field n) × Configuration n) : Differentiable ℝ (L · z) :=
    ((contDiff_vectorTailPosteriorLogDensity_initial_noise s β t p j z.2).comp
      (contDiff_id.prodMk (contDiff_const (c := z.1)))).differentiable (by simp)
  have h := integral_exp_derivative (P := vectorTailGaussianBase n j) L (fun z => d z.2) hs
    (fun y => measurable_vectorTailPosteriorLogDensity s β t p y j)
    (logDensity_derivative_measurable s β t p j) ((measurable_of_finite d).comp measurable_snd)
    hd (2*Real.sqrt (n:ℝ)).toNNReal (vectorTailPosteriorLogDensity_lipschitz s β t p j hj)
    x (integrable_vectorTailPosterior_exp s β t p x j hj)
  have he : (fun y => ∫ z, Real.exp (L y z)*d z.2 ∂vectorTailGaussianBase n j) =
      vectorConditionalMean s β t p (fun _ => 0) d j 0 :=
    funext fun y => integral_vectorTailPosterior_exp_spin s β t p y j hj d
  rw [← he,h.2.fderiv,ContinuousLinearMap.integral_apply h.1]
  rfl

end
end SKSharp.Energy
