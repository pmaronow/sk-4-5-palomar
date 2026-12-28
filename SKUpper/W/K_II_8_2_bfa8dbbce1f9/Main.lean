module
public import SKUpper.Statements.II.FinitePinnedPosteriorParts
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import QuantitativePaper.VectorPosteriorBL
import QuantitativePaper.PosteriorMetricCalculus

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped ENNReal BigOperators ContDiff InnerProductSpace Topology

namespace SKUpper

set_option maxHeartbeats 1200000
set_option maxSynthPendingDepth 128

private def hessianEnergy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (V f : E → ℝ) (x : E) : ℝ :=
  inner ℝ (gradient f x) (Ring.inverse (hessianOperator V x) (gradient f x))

private theorem hessian_coercive {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {V : E → ℝ}
    (hV : ∀ x z, ‖z‖ ^ 2 ≤ directionalHessian V x z) (x z : E) :
    ‖z‖ ^ 2 ≤ inner ℝ z (hessianOperator V x z) := by
  rw [real_inner_comm (hessianOperator V x z) z, inner_hessianOperator]
  exact hV x z

private theorem hessianEnergy_continuous {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {V f : E → ℝ}
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (hco : ∀ x z, ‖z‖ ^ 2 ≤ directionalHessian V x z) :
    Continuous (hessianEnergy V f) := by
  have hb := contDiff_gradient_two f (hf.of_le (by simp))
  have hA := contDiff_hessianOperator V (hV.of_le (by simp))
  have hunit x := isUnit_of_coercive (hessianOperator V x) 1 (by norm_num)
    (fun z => by simpa only [one_mul] using hessian_coercive hco x z)
  exact (hb.inner ℝ (contDiff_inverseFamily _ _ hA hb hunit)).continuous

private theorem hessianEnergy_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {V f : E → ℝ}
    (hco : ∀ x z, ‖z‖ ^ 2 ≤ directionalHessian V x z) {B : ℝ}
    (hf : ∀ x, ‖fderiv ℝ f x‖ ≤ B) (x : E) : ‖hessianEnergy V f x‖ ≤ B ^ 2 := by
  have hI : ‖Ring.inverse (hessianOperator V x)‖ ≤ 1 := by
    simpa only [inv_one] using norm_ringInverse_le_of_coercive (hessianOperator V x)
      1 (by norm_num) (fun z => by simpa only [one_mul] using hessian_coercive hco x z)
  have hg : ‖gradient f x‖ ≤ B := by simpa only [gradient, LinearIsometryEquiv.norm_map] using hf x
  have hv : ‖Ring.inverse (hessianOperator V x) (gradient f x)‖ ≤ B :=
    ((Ring.inverse (hessianOperator V x)).le_opNorm _).trans
      (by simpa only [one_mul] using mul_le_mul hI hg (norm_nonneg _) zero_le_one)
  exact (abs_real_inner_le_norm _ _).trans
    (by simpa only [pow_two] using mul_le_mul hg hv (norm_nonneg _) ((norm_nonneg _).trans hg))

private theorem smoothCompactApproximation {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {f : E → ℝ} {B : ℝ}
    (hf : ContDiff ℝ ∞ f) (hfb : ∀ x, |f x| ≤ B) (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ B) :
    ∃ (g : ℕ → E → ℝ) (K : ℝ),
      (∀ n, ContDiff ℝ ∞ (g n) ∧ HasCompactSupport (g n)) ∧
      (∀ n x, |g n x| ≤ B ∧ ‖fderiv ℝ (g n) x‖ ≤ K) ∧
      (∀ x, ∀ᶠ n in atTop, g n =ᶠ[𝓝 x] f) := by
  let bump : ContDiffBump (0 : E) := ⟨1, 2, by norm_num, by norm_num⟩
  let L (n : ℕ) : E →L[ℝ] E := ((n : ℝ) + 1)⁻¹ • ContinuousLinearMap.id ℝ E
  let b (n : ℕ) : E → ℝ := fun x => bump (L n x)
  have hL (n : ℕ) : ‖L n‖ ≤ 1 := by
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := le_add_of_nonneg_left (Nat.cast_nonneg n)
    dsimp only [L]
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn) (norm_nonneg _)).trans
      (by simpa only [one_mul] using (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := E)))
  have hbc : ContDiff ℝ ∞ (bump : E → ℝ) := bump.contDiff
  have hb (n : ℕ) : ContDiff ℝ ∞ (b n) := hbc.comp (L n).contDiff
  obtain ⟨D, hD, hDb⟩ := bump.hasCompactSupport.exists_bound_iteratedFDeriv hbc 1
  have hbd (n : ℕ) (x : E) : ‖fderiv ℝ (b n) x‖ ≤ D := by
    change ‖fderiv ℝ ((bump : E → ℝ) ∘ L n) x‖ ≤ D
    rw [fderiv_comp x (hbc.differentiable (by simp) _) (L n).differentiableAt,
      (L n).fderiv]
    have hd := hDb 1 le_rfl (L n x)
    rw [norm_iteratedFDeriv_one] at hd
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (by simpa only [mul_one] using mul_le_mul hd (hL n) (norm_nonneg _) hD)
  refine ⟨fun n x => b n x * f x, B + D * B, ?_, ?_, ?_⟩
  · intro n
    refine ⟨(hb n).mul hf, ?_⟩
    apply (isCompact_closedBall (0 : E) (2 * ((n : ℝ) + 1))).of_isClosed_subset
      isClosed_closure
    apply closure_minimal _ Metric.isClosed_closedBall
    intro x hx
    by_contra hn
    apply hx
    have hnx : 2 * ((n : ℝ) + 1) ≤ ‖x‖ := by
      exact (lt_of_not_ge (by simpa only [Metric.mem_closedBall, dist_zero_right] using hn)).le
    have hzero : b n x = 0 := by
      apply bump.zero_of_le_dist
      change 2 ≤ dist (L n x) 0
      rw [dist_zero_right]
      change 2 ≤ ‖((n : ℝ) + 1)⁻¹ • x‖
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
      exact (le_div_iff₀ (by positivity)).2 hnx
    exact mul_eq_zero_of_left hzero _
  · intro n x
    have hbn : ‖b n x‖ ≤ 1 := by
      rw [Real.norm_of_nonneg bump.nonneg]
      exact bump.le_one
    have hB := (abs_nonneg _).trans (hfb x)
    refine ⟨?_, ?_⟩
    · rw [abs_mul, ← Real.norm_eq_abs (b n x)]
      simpa only [one_mul] using mul_le_mul hbn (hfb x) (abs_nonneg _) zero_le_one
    · rw [fderiv_fun_mul (hb n |>.differentiable (by simp) x) (hf.differentiable (by simp) x)]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul]
      have h1 := mul_le_mul (hfb x) (hbd n x) (norm_nonneg _) hB
      have h2 := mul_le_mul hbn (hfd x) (norm_nonneg _) zero_le_one
      simpa only [Real.norm_eq_abs, abs_of_nonneg bump.nonneg, one_mul, mul_comm B D]
        using add_le_add h2 h1
  · intro x
    obtain ⟨m, hm⟩ := exists_nat_gt ‖x‖
    filter_upwards [eventually_ge_atTop m] with n hn
    have hball : L n x ∈ Metric.ball (0 : E) bump.rIn := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖((n : ℝ) + 1)⁻¹ • x‖ < 1
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ← div_eq_inv_mul]
      change ‖x‖ / ((n : ℝ) + 1) < 1
      have hmn : (m : ℝ) ≤ n := by exact_mod_cast hn
      exact (div_lt_iff₀ (by positivity)).2 (by linarith)
    filter_upwards [(bump.eventuallyEq_one_of_mem_ball hball).comp_tendsto
      (L n).continuous.continuousAt] with y hy
    rw [show b n y = 1 from hy, one_mul]

private theorem variance_le_hessianEnergy {ι : Type*} [Fintype ι] [Nonempty ι]
    (V f : EuclideanSpace ℝ ι → ℝ) [IsProbabilityMeasure (posteriorDensityMeasure V)]
    (hV : ContDiff ℝ ∞ V) (hf : ContDiff ℝ ∞ f)
    (hco : ∀ x z, ‖z‖ ^ 2 ≤ directionalHessian V x z)
    (hjets : ∀ n : ℕ, 3 ≤ n → ∃ A : ℝ, ∀ x, ‖iteratedFDeriv ℝ n V x‖ ≤ A)
    (B : ℝ) (hfb : ∀ x, |f x| ≤ B) (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ B) :
    variance f (posteriorDensityMeasure V) ≤ ∫ x, hessianEnergy V f x ∂posteriorDensityMeasure V := by
  let μ := posteriorDensityMeasure V
  obtain ⟨g, K, hgs, hgb, hge⟩ := smoothCompactApproximation hf hfb hfd
  obtain ⟨A₃, hA₃⟩ := hjets 3 le_rfl
  obtain ⟨A₄, hA₄⟩ := hjets 4 (by omega)
  have hBL (n : ℕ) : variance (g n) μ ≤ ∫ x, hessianEnergy V (g n) x ∂μ := by
    obtain ⟨D, _, hD⟩ := (hgs n).2.exists_bound_iteratedFDeriv (𝕜 := ℝ) (hgs n).1 3
    exact posterior_brascamp_lieb_canonical_of_jet_bounds_finite V (g n)
      (hV.of_le (by simp)) ((hgs n).1.of_le (by simp)) 1 A₃ A₄ D D D B (by norm_num)
      (fun x z => by simpa only [one_mul] using hco x z) (fun x => (hgb n x).1)
      hA₃ hA₄ (hD 1 (by omega)) (hD 2 (by omega)) (hD 3 le_rfl)
  have hlim (p : ℕ) : Tendsto (fun n => ∫ x, g n x ^ p ∂μ) atTop (𝓝 (∫ x, f x ^ p ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => B ^ p)
      (.of_forall fun n => ((hgs n).1.continuous.pow p).aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun x => by
        rw [norm_pow, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hgb n x).1 _)
      (integrable_const _) (.of_forall fun x => tendsto_const_nhds.congr'
        ((hge x).mono fun n h => (congrArg (fun t : ℝ => t ^ p) h.eq_of_nhds.symm)))
  have hv : Tendsto (fun n => variance (g n) μ) atTop (𝓝 (variance f μ)) := by
    have hg2 (n : ℕ) : MemLp (g n) 2 μ :=
      MemLp.of_bound (hgs n).1.continuous.aestronglyMeasurable B
        (.of_forall fun x => (hgb n x).1)
    have hf2 : MemLp f 2 μ := MemLp.of_bound hf.continuous.aestronglyMeasurable B (.of_forall hfb)
    simp_rw [variance_eq_sub (hg2 _), variance_eq_sub hf2]
    simpa only [Pi.pow_apply, pow_one] using (hlim 2).sub ((hlim 1).pow 2)
  have he : Tendsto (fun n => ∫ x, hessianEnergy V (g n) x ∂μ) atTop
      (𝓝 (∫ x, hessianEnergy V f x ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ => K ^ 2)
      (.of_forall fun n => (hessianEnergy_continuous hV (hgs n).1 hco).aestronglyMeasurable)
      (.of_forall fun n => .of_forall (hessianEnergy_norm_le hco fun x => (hgb n x).2))
      (integrable_const _) (.of_forall fun x => tendsto_const_nhds.congr'
        ((hge x).mono fun n h => by simp only [hessianEnergy, gradient, h.fderiv_eq]))
  exact le_of_tendsto_of_tendsto' hv he hBL

private theorem fixedPin_variance {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) (f : VectorGaussianSpace N k → ℝ)
    [IsProbabilityMeasure (G.posterior ε σ)] (hf : ContDiff ℝ ∞ f)
    (hV : ContDiff ℝ ∞ (G.potential ε σ))
    (hco : ∀ x z, ‖z‖ ^ 2 ≤ directionalHessian (G.potential ε σ) x z)
    (hjets : ∀ n : ℕ, 3 ≤ n → ∃ A : ℝ, ∀ x, ‖iteratedFDeriv ℝ n (G.potential ε σ) x‖ ≤ A)
    (B : ℝ) (hfb : ∀ x, |f x| ≤ B) (hfd : ∀ x, ‖fderiv ℝ f x‖ ≤ B) :
    variance f (G.posterior ε σ) ≤ ∫ x, G.inverseEnergy ε σ f x ∂G.posterior ε σ := by
  let V := G.potential ε σ
  let VN := normalizedPosteriorPotential V
  have : Nonempty (VectorGaussianIndex N k) := ⟨Sum.inl none⟩
  have : IsProbabilityMeasure (posteriorDensityMeasure VN) :=
    inferInstanceAs (IsProbabilityMeasure (G.posterior ε σ))
  have hcn (x z) : ‖z‖ ^ 2 ≤ directionalHessian VN x z := by
    unfold directionalHessian
    rw [← inner_hessianOperator, hessianOperator_normalizedPosteriorPotential, inner_hessianOperator]
    exact hco x z
  have hjn (n : ℕ) (hn : 3 ≤ n) : ∃ A : ℝ, ∀ x, ‖iteratedFDeriv ℝ n VN x‖ ≤ A := by
    obtain ⟨A, hA⟩ := hjets n hn
    exact ⟨A, fun x => by
      rw [iteratedFDeriv_normalizedPosteriorPotential V hV (by omega)]
      exact hA x⟩
  change variance f (posteriorDensityMeasure VN) ≤
    ∫ x, hessianEnergy V f x ∂posteriorDensityMeasure VN
  simpa only [hessianEnergy, VN, hessianOperator_normalizedPosteriorPotential]
    using variance_le_hessianEnergy VN f (hV.add contDiff_const) hf hcn hjn B hfb hfd

private theorem integral_pinSlices {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    [Fintype S] [MeasurableSingletonClass S] {μ : Measure (X × S)}
    (ν : S → Measure X)
    (hν : ∀ s, (μ.restrict {p | p.2 = s}).map Prod.fst = μ {p | p.2 = s} • ν s)
    (f : X → S → ℝ) (hf : ∀ s, Measurable (fun x => f x s))
    (hi : Integrable (fun p => f p.1 p.2) μ) :
    (∫ p, f p.1 p.2 ∂μ) =
      ∑ s, (μ {p | p.2 = s}).toReal * ∫ x, f x s ∂ν s := by
  let A (s : S) : Set (X × S) := {p | p.2 = s}
  have hA (s : S) : MeasurableSet (A s) := measurable_snd (measurableSet_singleton s)
  have hd : Pairwise (fun s t => Disjoint (A s) (A t)) := by
    intro s t hst
    exact Set.disjoint_left.mpr (fun p (hs : p.2 = s) (ht : p.2 = t) => hst (hs.symm.trans ht))
  have hu : ⋃ s, A s = univ := by ext p; simp [A]
  have hsum := integral_iUnion_fintype hA hd (fun s => hi.integrableOn (s := A s))
  rw [hu, setIntegral_univ] at hsum
  rw [hsum]
  apply Finset.sum_congr rfl
  intro s _
  calc
    ∫ p in A s, f p.1 p.2 ∂μ = ∫ p in A s, f p.1 s ∂μ :=
      setIntegral_congr_fun (hA s) (fun p (hp : p.2 = s) => by rw [hp])
    _ = ∫ x, f x s ∂(μ.restrict (A s)).map Prod.fst :=
      (integral_map measurable_fst.aemeasurable (hf s).aestronglyMeasurable).symm
    _ = _ := by rw [hν s, integral_smul_measure, smul_eq_mul]

private theorem pinVariance {N k : ℕ} (G : FinitePinGrid N k)
    (h : FinitePinnedPosteriorLiftedFinitePosteriorStatement) (hN : 0 < N)
    (ε : ℝ) (hε : 0 ≤ ε) (F : VectorGaussianSpace N k → Configuration N → ℝ)
    (hF : BoundedSmoothPinTest F) :
    (∀ σ : Configuration N,
      variance (fun z => F z σ) (G.posterior ε σ) ≤
        ∫ z, G.inverseEnergy ε σ (fun w => F w σ) z ∂G.posterior ε σ) ∧
    (PinGaugeInvariant F →
      variance (fun z => F z.1 z.2) (G.markedLaw ε) ≤
        ∫ z, G.inverseEnergy ε z.2 (fun w => F w z.2) z.1 ∂G.markedLaw ε) := by
  obtain ⟨_, hprob, hs, hgauge⟩ := h N k G hN ε hε
  obtain ⟨hFs, B, hB⟩ := hF
  have hfixed (σ : Configuration N) :
      variance (fun z => F z σ) (G.posterior ε σ) ≤
        ∫ z, G.inverseEnergy ε σ (fun w => F w σ) z ∂G.posterior ε σ := by
    obtain ⟨_, hprobσ, _, _, hV, hco, hjets⟩ := hs σ
    exact fixedPin_variance G ε σ (fun z => F z σ) (hFs σ) hV hco hjets B
      (fun x => (hB x σ).1) (fun x => (hB x σ).2)
  refine ⟨hfixed, ?_⟩
  intro hinv
  let μ := G.markedLaw ε
  let ν := G.posterior ε
  have : IsProbabilityMeasure μ := hprob
  let weight (σ : Configuration N) := (μ {p | p.2 = σ}).toReal
  have hsplit (f : VectorGaussianSpace N k → Configuration N → ℝ)
      (hf : ∀ σ, Measurable (fun x => f x σ)) (hi : Integrable (fun p => f p.1 p.2) μ) :
      (∫ p, f p.1 p.2 ∂μ) = ∑ σ, weight σ * ∫ x, f x σ ∂ν σ :=
    integral_pinSlices ν (fun σ => (hs σ).2.2.1) f hf hi
  have hweight : ∑ σ, weight σ = 1 := by
    have h₁ (σ : Configuration N) : ∫ _ : VectorGaussianSpace N k, (1 : ℝ) ∂ν σ = 1 := by
      have : IsProbabilityMeasure (ν σ) := (hs σ).2.1
      simp
    simpa only [h₁, mul_one, integral_const, probReal_univ, smul_eq_mul, one_mul] using
      (hsplit (fun _ _ => 1) (fun _ => measurable_const) (integrable_const 1)).symm
  let τ : Configuration N := Classical.choice inferInstance
  let c := ∫ x, F x τ ∂ν τ
  have hc (σ : Configuration N) : (∫ x, F x σ ∂ν σ) = c :=
    hgauge F ⟨hFs, B, hB⟩ hinv σ τ
  have hm : Measurable (fun p : VectorGaussianSpace N k × Configuration N => F p.1 p.2) :=
    measurable_from_prod_countable_left fun σ => (hFs σ).continuous.measurable
  have hcμ : (∫ p, F p.1 p.2 ∂μ) = c := by
    rw [hsplit F (fun σ => (hFs σ).continuous.measurable)
      ((integrable_const B).mono' hm.aestronglyMeasurable (.of_forall fun p => (hB p.1 p.2).1))]
    simp_rw [hc]
    rw [← Finset.sum_mul, hweight, one_mul]
  let E (z : VectorGaussianSpace N k) (σ : Configuration N) :=
    G.inverseEnergy ε σ (fun w => F w σ) z
  have hEm (σ : Configuration N) : Measurable (fun z => E z σ) := by
    obtain ⟨_, _, _, _, hV, hco, _⟩ := hs σ
    exact (hessianEnergy_continuous hV (hFs σ) hco).measurable
  have hEi : Integrable (fun p => E p.1 p.2) μ := by
    apply (integrable_const (B ^ 2)).mono'
      (measurable_from_prod_countable_left hEm).aestronglyMeasurable
    exact .of_forall fun p => by
      obtain ⟨_, _, _, _, _, hco, _⟩ := hs p.2
      exact hessianEnergy_norm_le hco (fun x => (hB x p.2).2) p.1
  have hsq (σ : Configuration N) : Continuous (fun z => (F z σ - c) ^ 2) :=
    ((hFs σ).continuous.sub continuous_const).pow 2
  have hsi : Integrable (fun p => (F p.1 p.2 - c) ^ 2) μ := by
    apply (integrable_const ((B + |c|) ^ 2)).mono' ((hm.sub measurable_const).pow_const 2).aestronglyMeasurable
    refine .of_forall fun p => ?_
    rw [norm_pow, Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg (F p.1 p.2 - c))
      ((abs_sub (F p.1 p.2) c).trans (by linarith [(hB p.1 p.2).1])) 2
  change variance (fun p => F p.1 p.2) μ ≤ ∫ p, E p.1 p.2 ∂μ
  rw [variance_eq_integral hm.aemeasurable, hcμ,
    hsplit (fun z σ => (F z σ - c) ^ 2) (fun σ => (hsq σ).measurable) hsi, hsplit E hEm hEi]
  apply Finset.sum_le_sum
  intro σ _
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  rw [← hc σ, ← variance_eq_integral (hFs σ).continuous.measurable.aemeasurable]
  exact hfixed σ

private def liftCoordinate (N k : ℕ) : VectorGaussianSpace N k →L[ℝ] VectorParameter N :=
  (0 : VectorGaussianSpace N k →L[ℝ] (Couplings N × ℝ)).prod
    ((ContinuousLinearMap.proj (0 : Fin (k+2))).comp
      ((ContinuousLinearMap.snd ℝ _ _).comp (vectorEuclideanCoordinatesLinear N k)))

private def pinState {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) (i : Fin (k+2)) :
    VectorGaussianSpace N k →L[ℝ] VectorParameter N :=
  vectorEuclideanStateLinear G.scheme G.β (1-G.ρ) i.succ.val + Real.sqrt ε • liftCoordinate N k

private theorem pinState_apply {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) (i : Fin (k+2))
    (z : VectorGaussianSpace N k) :
    pinState G ε i z = ((vectorEuclideanCoordinates N k z).1, G.field ε i z) := by
  have hi : Fin.ofNat (k+3) i.succ.val = i.succ :=
    Fin.ext (Nat.mod_eq_of_lt i.succ.isLt)
  simp only [pinState, add_apply, smul_apply,
    vectorEuclideanStateLinear_apply, hi, liftCoordinate, ContinuousLinearMap.prod_apply,
    zero_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    vectorEuclideanCoordinatesLinear_apply, FinitePinGrid.field]
  apply Prod.ext
  · change (vectorCoordinateHistory G.scheme G.β (1-G.ρ)
        (vectorEuclideanCoordinates N k z) i.succ).1 +
        Real.sqrt ε • (0 : Couplings N × ℝ) = (vectorEuclideanCoordinates N k z).1
    rw [vectorCoordinateHistory_disorder, smul_zero, add_zero]
  · rfl

private theorem value_at_state {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) (i : Fin (k+2))
    (z : VectorGaussianSpace N k) (e : Field N) :
    G.value ε i z e =
      vectorRecursion G.scheme G.β (1-G.ρ) (pinState G ε i z).1 (k+1-i.val)
        ((pinState G ε i z).2 + e) := by
  rw [pinState_apply]
  rfl

private theorem value_joint {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) (i : Fin (k+2)) :
    ContDiff ℝ ∞ (fun p : VectorGaussianSpace N k × Field N => G.value ε i p.1 p.2) ∧
      ConvexOn ℝ univ (fun p : VectorGaussianSpace N k × Field N => G.value ε i p.1 p.2) := by
  let L := (pinState G ε i).coprod (ContinuousLinearMap.inr ℝ (Couplings N × ℝ) (Field N))
  let f (p : VectorParameter N) := vectorRecursion G.scheme G.β (1-G.ρ) p.1 (k+1-i.val) p.2
  have he : (fun p : VectorGaussianSpace N k × Field N => G.value ε i p.1 p.2) = f ∘ L := by
    funext p
    rw [value_at_state]
    simp [f, L, ContinuousLinearMap.coprod_apply]
  rw [he]
  exact ⟨(contDiff_vectorRecursion_joint G.scheme G.β (1-G.ρ) _).comp L.contDiff,
    (convexOn_vectorRecursion_joint G.scheme G.β (1-G.ρ) _).comp_linearMap L.toLinearMap⟩

private theorem freeMass_nonneg {N k : ℕ} (G : FinitePinGrid N k) (i : Fin (k+2)) :
    0 ≤ G.freeMass i := by
  unfold FinitePinGrid.freeMass
  by_cases h₀ : i = 0
  · subst i
    simpa using sub_nonneg.mpr G.floorLeRoot
  by_cases hi : i.val = k+1
  · simp [h₀, hi, G.scheme.m_top]
  · simp only [ite_eq_right h₀, ite_eq_right hi, sub_nonneg]
    exact G.scheme.m_mono i.val (by omega)

private def terminalLinear {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) (σ : Configuration N) :
    VectorGaussianSpace N k →L[ℝ] ℝ :=
  (vectorTerminalLinear N G.β (1-G.ρ) σ).comp (pinState G ε (Fin.last (k+1)))

private theorem terminalLinear_apply {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) (z : VectorGaussianSpace N k) :
    terminalLinear G ε σ z = G.terminalEnergy ε σ z := by
  rw [terminalLinear, ContinuousLinearMap.comp_apply, vectorTerminalLinear_apply, pinState_apply]
  rfl

private theorem potential_hessian {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) (z : VectorGaussianSpace N k) :
    hessianOperator (G.potential ε σ) z = 1 + ∑ i, G.freeMass i • G.driverHessian ε i z := by
  let Q (x : VectorGaussianSpace N k) := ‖x‖ ^ 2 / 2
  let T := -(terminalLinear G ε σ)
  let f (i : Fin (k+2)) (x : VectorGaussianSpace N k) := G.freeMass i * G.value ε i x 0
  have hV (i : Fin (k+2)) : ContDiff ℝ 2 (fun x => G.value ε i x 0) :=
    ((value_joint G ε i).1.of_le (by simp)).comp
      (ContinuousLinearMap.inl ℝ (VectorGaussianSpace N k) (Field N)).contDiff
  have hf (i : Fin (k+2)) : ContDiff ℝ 2 (f i) := contDiff_const.mul (hV i)
  have hQ' : ContDiff ℝ 2 Q := (contDiff_norm_sq ℝ).div_const 2
  have hQ : hessianOperator Q z = 1 := by
    rw [← hessianOperator_standardGaussianPotential z]
    exact (congrFun (hessianOperator_add_const Q _) z).symm
  have he : G.potential ε σ = fun x => (Q x + T x) + ∑ i, f i x := by
    funext x
    simp [Q, T, f, FinitePinGrid.potential, terminalLinear_apply, sub_eq_add_neg]
  rw [he, hessianOperator_add _ _ (hQ'.add T.contDiff) (ContDiff.sum fun i _ => hf i),
    hessianOperator_add _ _ hQ' T.contDiff, hQ, hessianOperator_linear, add_zero,
    hessianOperator_finite_sum _ _ (fun i _ => hf i)]
  simp_rw [f, hessianOperator_const_mul _ (hV _), FinitePinGrid.driverHessian]

private theorem joint_hessian_nonneg
    {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (P : E × H → ℝ) (hP : ContDiff ℝ 2 P) (hc : ConvexOn ℝ univ P)
    (z a : E) (e : H) :
    0 ≤ inner ℝ (hessianOperator (fun x => P (x,0)) z a) a +
      inner ℝ e (hessianOperator (fun t => P (z,t)) 0 e) -
      2 * inner ℝ (fderiv ℝ (fun t => gradient (fun x => P (x,t)) z) 0 e) a := by
  let L := ContinuousLinearMap.inl ℝ E H
  let R := ContinuousLinearMap.inr ℝ E H
  let CL := (ContinuousLinearMap.compL ℝ E (E × H) ℝ).flip L
  let CR := (ContinuousLinearMap.compL ℝ H (E × H) ℝ).flip R
  let D := fderiv ℝ (fderiv ℝ P) (z,0)
  have hP₁ := hP.differentiable (by norm_num)
  have hP₂ := (hP.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hL (x : E) (t : H) :
      fderiv ℝ (fun w => P (w,t)) x = CL (fderiv ℝ P (x,t)) :=
    ((hP₁ (x,t)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x t)).fderiv
  have hR (x : E) (t : H) :
      fderiv ℝ (fun u => P (x,u)) t = CR (fderiv ℝ P (x,t)) :=
    ((hP₁ (x,t)).hasFDerivAt.comp t (hasFDerivAt_prodMk_right x t)).fderiv
  have hD₁ : HasFDerivAt (fun x : E => fderiv ℝ P (x,0)) (D.comp L) z :=
    ((hP₂ (z,0)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z 0))
  have hD₂ : HasFDerivAt (fun t : H => fderiv ℝ P (z,t)) (D.comp R) 0 :=
    ((hP₂ (z,0)).hasFDerivAt.comp 0 (hasFDerivAt_prodMk_right z 0))
  have h₁ : inner ℝ (hessianOperator (fun x => P (x,0)) z a) a = D (a,0) (a,0) := by
    have hd : fderiv ℝ (fun x => CL (fderiv ℝ P (x,0))) z = CL.comp (D.comp L) :=
      (CL.hasFDerivAt.comp z hD₁).fderiv
    rw [inner_hessianOperator, funext (fun x => hL x 0), hd]
    rfl
  have h₂ : inner ℝ e (hessianOperator (fun t => P (z,t)) 0 e) = D (0,e) (0,e) := by
    have hd : fderiv ℝ (fun t => CR (fderiv ℝ P (z,t))) 0 = CR.comp (D.comp R) :=
      (CR.hasFDerivAt.comp 0 hD₂).fderiv
    rw [real_inner_comm (hessianOperator (fun t => P (z,t)) 0 e) e, inner_hessianOperator,
      funext (hR z), hd]
    rfl
  let dual := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heq : (fun t => gradient (fun x => P (x,t)) z) =
      fun t => (dual.comp CL) (fderiv ℝ P (z,t)) := by
    funext t
    rw [gradient, hL]
    rfl
  have h₃ : inner ℝ (fderiv ℝ (fun t => gradient (fun x => P (x,t)) z) 0 e) a =
      D (0,e) (a,0) := by
    have hd : fderiv ℝ (fun t => (dual.comp CL) (fderiv ℝ P (z,t))) 0 =
        (dual.comp CL).comp (D.comp R) := ((dual.comp CL).hasFDerivAt.comp 0 hD₂).fderiv
    rw [heq, hd]
    exact InnerProductSpace.toDual_symm_apply (x := a) (y := CL (D (0,e)))
  have hs : D (a,0) (0,e) = D (0,e) (a,0) :=
    (hP.contDiffAt.isSymmSndFDerivAt (by norm_num)).eq _ _
  have hn := directionalHessian_nonneg_of_convex P hP hc (z,0) (a,-e)
  change 0 ≤ D (a,-e) (a,-e) at hn
  rw [← show (a,0) - (0,e) = (a,-e) by simp] at hn
  simp only [map_sub, sub_apply, hs] at hn
  rw [h₁, h₂, h₃]
  linarith

private theorem pinBlock {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) (F : VectorGaussianSpace N k → ℝ)
    (z : VectorGaussianSpace N k) (e : Fin (k+2) → Field N)
    (hco : ∀ x y, ‖y‖ ^ 2 ≤ directionalHessian (G.potential ε σ) x y)
    (hF : gradient F z = ∑ i, G.freeMass i • G.mixedHessian ε i z (e i)) :
    G.inverseEnergy ε σ F z ≤ ∑ i, G.freeMass i *
      inner ℝ (e i) (G.fieldHessian ε i z (e i)) := by
  let A := hessianOperator (G.potential ε σ) z
  let b := gradient F z
  let u := Ring.inverse A b
  have hunit := isUnit_of_coercive A 1 (by norm_num)
    (fun v => by simpa only [one_mul] using hessian_coercive hco z v)
  have hsolve : A u = b := by
    simpa only [mul_apply_eq_comp, one_apply_eq_self, u] using
      congrArg (fun C : VectorGaussianSpace N k →L[ℝ] VectorGaussianSpace N k => C b)
        (Ring.mul_inverse_cancel A hunit)
  let d (i : Fin (k+2)) := inner ℝ (G.driverHessian ε i z u) u
  let q (i : Fin (k+2)) := inner ℝ (e i) (G.fieldHessian ε i z (e i))
  let m (i : Fin (k+2)) := inner ℝ (G.mixedHessian ε i z (e i)) u
  have hd : inner ℝ b u = ‖u‖ ^ 2 + ∑ i, G.freeMass i * d i := by
    rw [← hsolve, show A = _ from potential_hessian G ε σ z]
    simp only [add_apply, one_apply_eq_self,
      sum_apply, smul_apply, inner_add_left,
      sum_inner, real_inner_smul_left, real_inner_self_eq_norm_sq, d]
  have hm : inner ℝ b u = ∑ i, G.freeMass i * m i := by
    rw [show b = _ from hF, sum_inner]
    simp only [real_inner_smul_left, m]
  have hpos (i : Fin (k+2)) : 0 ≤ d i + q i - 2 * m i :=
    joint_hessian_nonneg _ ((value_joint G ε i).1.of_le (by simp)) (value_joint G ε i).2 z u (e i)
  have hsum : 0 ≤ ∑ i, G.freeMass i * (d i + q i - 2 * m i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (freeMass_nonneg G i) (hpos i)
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hsum
  simp_rw [show ∀ i : Fin (k+2), G.freeMass i * (2 * m i) = 2 * (G.freeMass i * m i)
    from fun _ => by ring] at hsum
  rw [← Finset.mul_sum, ← hm] at hsum
  change inner ℝ b u ≤ ∑ i, G.freeMass i * q i
  linarith [sq_nonneg ‖u‖]

private theorem tendsto_densityIntegral {X T : Type*} [MeasurableSpace X]
    {μ : Measure X} {l : Filter T} [l.IsCountablyGenerated]
    (ρ f : T → X → ℝ) (ρ₀ f₀ : X → ℝ) (B : ℝ)
    (hρ₀ : Integrable ρ₀ μ) (hρ₀pos : ∀ x, 0 ≤ ρ₀ x) (hρ₀mass : ∫ x, ρ₀ x ∂μ = 1)
    (hρ : ∀ᶠ t in l, Integrable (ρ t) μ ∧ (∀ x, 0 ≤ ρ t x) ∧ ∫ x, ρ t x ∂μ = 1)
    (hf : ∀ t, Measurable (f t))
    (hb : ∀ᶠ t in l, ∀ x, ‖f t x‖ ≤ B)
    (hρlim : ∀ x, Tendsto (fun t => ρ t x) l (𝓝 (ρ₀ x)))
    (hflim : ∀ x, Tendsto (fun t => f t x) l (𝓝 (f₀ x))) :
    Tendsto (fun t => ∫ x, ρ t x * f t x ∂μ) l (𝓝 (∫ x, ρ₀ x * f₀ x ∂μ)) := by
  let m (t : T) (x : X) := min (ρ t x) (ρ₀ x)
  have hm (t : T) (hi : Integrable (ρ t) μ) : AEStronglyMeasurable (m t) μ :=
    continuous_min.comp_aestronglyMeasurable
      (hi.aestronglyMeasurable.prodMk hρ₀.aestronglyMeasurable)
  have hmpos (t : T) (ht : ∀ x, 0 ≤ ρ t x) (x : X) : 0 ≤ m t x :=
    le_min (ht x) (hρ₀pos x)
  have hmi (t : T) (hi : Integrable (ρ t) μ) (hpos : ∀ x, 0 ≤ ρ t x) :
      Integrable (m t) μ :=
    hρ₀.mono' (hm t hi) (.of_forall fun x => by
      rw [Real.norm_of_nonneg (hmpos t hpos x)]
      exact min_le_right _ _)
  have hmlim (x : X) : Tendsto (fun t => m t x) l (𝓝 (ρ₀ x)) := by
    simpa only [min_self] using (hρlim x).min (tendsto_const_nhds (x := ρ₀ x))
  have hmint : Tendsto (fun t => ∫ x, m t x ∂μ) l (𝓝 1) := by
    rw [← hρ₀mass]
    apply tendsto_integral_filter_of_dominated_convergence ρ₀
      (hρ.mono fun t ht => hm t ht.1) _ hρ₀ (.of_forall hmlim)
    exact hρ.mono fun t ht => .of_forall fun x => by
      rw [Real.norm_of_nonneg (hmpos t ht.2.1 x)]
      exact min_le_right _ _
  have hmf : Tendsto (fun t => ∫ x, m t x * f t x ∂μ) l (𝓝 (∫ x, ρ₀ x * f₀ x ∂μ)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun x => ρ₀ x * B)
      (hρ.mono fun t ht => (hm t ht.1).mul (hf t).aestronglyMeasurable)
      _ (hρ₀.mul_const B) (.of_forall fun x => (hmlim x).mul (hflim x))
    filter_upwards [hρ, hb] with t ht htB
    exact .of_forall fun x => by
      rw [Pi.mul_apply, norm_mul, Real.norm_of_nonneg (hmpos t ht.2.1 x)]
      exact mul_le_mul (min_le_right _ _) (htB x) (norm_nonneg _) (hρ₀pos x)
  let J (t : T) := ∫ x, (ρ t x - m t x) * f t x ∂μ
  have hdiff : Tendsto J l (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun t => (1 - ∫ x, m t x ∂μ) * B)
    · filter_upwards [hρ, hb] with t ht htB
      rcases ht with ⟨hi, hpos, hmass⟩
      have hmin := hmi t hi hpos
      have hnonneg (x : X) : 0 ≤ ρ t x - m t x := sub_nonneg.mpr (min_le_left _ _)
      have hbnd : (∫ x, (ρ t x - m t x) * B ∂μ) = (1 - ∫ x, m t x ∂μ) * B := by
        rw [integral_mul_const, integral_sub hi hmin, hmass]
      rw [← hbnd]
      apply norm_integral_le_of_norm_le ((hi.sub hmin).mul_const B)
      exact .of_forall fun x => by
        rw [norm_mul, Real.norm_of_nonneg (hnonneg x)]
        exact mul_le_mul_of_nonneg_left (htB x) (hnonneg x)
    · have hconst : Tendsto (fun _ : T => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
      have hremain : Tendsto (fun t => 1 - ∫ x, m t x ∂μ) l (𝓝 0) := by
        simpa only [sub_self] using hconst.sub hmint
      simpa only [zero_mul] using hremain.mul_const B
  have heq : (fun t => J t + ∫ x, m t x * f t x ∂μ) =ᶠ[l]
      fun t => ∫ x, ρ t x * f t x ∂μ := by
    filter_upwards [hρ, hb] with t ht htB
    rcases ht with ⟨hi, hpos, _⟩
    have hmin := hmi t hi hpos
    have h₁ : Integrable (fun x => (ρ t x - m t x) * f t x) μ := by
      apply ((hi.sub hmin).norm.mul_const B).mono'
        ((hi.aestronglyMeasurable.sub (hm t hi)).mul (hf t).aestronglyMeasurable)
      exact .of_forall fun x => by
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul_of_nonneg_left (htB x) (norm_nonneg _)
    have h₂ : Integrable (fun x => m t x * f t x) μ := by
      apply (hmin.norm.mul_const B).mono' ((hm t hi).mul (hf t).aestronglyMeasurable)
      exact .of_forall fun x => by
        rw [Pi.mul_apply, norm_mul]
        exact mul_le_mul_of_nonneg_left (htB x) (norm_nonneg _)
    dsimp only [J]
    rw [← integral_add h₁ h₂]
    apply integral_congr_ae
    exact .of_forall fun x => by ring
  simpa only [zero_add] using (hdiff.add hmf).congr' heq

private theorem continuous_pinState {N k : ℕ} (G : FinitePinGrid N k) (i : Fin (k+2))
    (z : VectorGaussianSpace N k) : Continuous (fun ε => pinState G ε i z) := by
  change Continuous (fun ε => vectorEuclideanStateLinear G.scheme G.β (1-G.ρ) i.succ.val z +
    Real.sqrt ε • liftCoordinate N k z)
  exact continuous_const.add (Real.continuous_sqrt.smul continuous_const)

private theorem continuous_value_parameter {N k : ℕ} (G : FinitePinGrid N k)
    (i : Fin (k+2)) (z : VectorGaussianSpace N k) :
    Continuous (fun ε => G.value ε i z 0) := by
  simp only [value_at_state, add_zero]
  exact (contDiff_vectorRecursion_joint G.scheme G.β (1-G.ρ) (k+1-i.val)).continuous.comp
    (continuous_pinState G i z)

private theorem continuous_value_space {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) : Continuous (fun z => G.value ε i z 0) :=
  (value_joint G ε i).1.continuous.comp (continuous_id.prodMk continuous_const)

private theorem eventually_pinInterval : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with ε hε
  exact ⟨hε.1.le, hε.2⟩

private theorem rootNormalizer_tendsto {N k : ℕ} (G : FinitePinGrid N k) :
    Tendsto G.rootNormalizer (𝓝[>] 0) (𝓝 (G.rootNormalizer 0)) := by
  let i : Fin (k+2) := 0
  let A := vectorEuclideanStateLinear (n := N) G.scheme G.β (1-G.ρ) i.succ.val
  let L := liftCoordinate N k
  let f (p : VectorParameter N) := vectorRecursion G.scheme G.β (1-G.ρ) p.1 (k+1-i.val) p.2
  let K := (vectorJointLipschitzConstant N G.β (1-G.ρ) : ℝ)
  let D := |G.s| * K * (‖A‖ + ‖L‖)
  have hLip := vectorRecursion_joint_lipschitz (n := N) G.scheme G.β (1-G.ρ) (k+1-i.val)
  have hvalue (ε : ℝ) (z : VectorGaussianSpace N k) : G.value ε i z 0 = f (pinState G ε i z) := by
    rw [value_at_state, add_zero]
  have hnorm (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) (z : VectorGaussianSpace N k) :
      ‖pinState G ε i z‖ ≤ (‖A‖ + ‖L‖) * ‖z‖ := by
    apply (pinState G ε i).le_opNorm z |>.trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change ‖A + Real.sqrt ε • L‖ ≤ ‖A‖ + ‖L‖
    apply (norm_add_le _ _).trans
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hsq : Real.sqrt ε ≤ 1 := by simpa using Real.sqrt_le_sqrt hε.2
    exact add_le_add_right (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hsq (norm_nonneg L)) _
  have hdiff (ε : ℝ) (hε : ε ∈ Icc (0 : ℝ) 1) (z : VectorGaussianSpace N k) :
      |f (pinState G ε i z) - f 0| ≤ K * ((‖A‖ + ‖L‖) * ‖z‖) := by
    have hd := hLip.dist_le_mul (pinState G ε i z) 0
    change dist (f (pinState G ε i z)) (f 0) ≤ K * dist (pinState G ε i z) 0 at hd
    rw [Real.dist_eq, dist_zero_right] at hd
    exact hd.trans (mul_le_mul_of_nonneg_left (hnorm ε hε z) (by dsimp [K]; positivity))
  unfold FinitePinGrid.rootNormalizer
  apply tendsto_integral_filter_of_dominated_convergence
    (fun z : VectorGaussianSpace N k => Real.exp (G.s * f 0) * Real.exp (D * ‖z‖))
  · exact .of_forall fun ε =>
      (Real.continuous_exp.comp ((continuous_value_space G ε i).const_mul G.s)).aestronglyMeasurable
  · filter_upwards [eventually_pinInterval] with ε hε
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, hvalue]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (hdiff ε hε z) (abs_nonneg G.s)
    have habs := le_abs_self (G.s * (f (pinState G ε i z) - f 0))
    rw [abs_mul] at habs
    calc
      G.s * f (pinState G ε i z) = G.s * f 0 + G.s * (f (pinState G ε i z) - f 0) := by ring
      _ ≤ G.s * f 0 + D * ‖z‖ := by
        apply add_le_add_right
        exact (habs.trans h).trans_eq (by dsimp only [D]; ring)
  · exact (SYK.integrable_exp_mul_norm (ι := VectorGaussianIndex N k) D).const_mul _
  · exact .of_forall fun z =>
      (Real.continuous_exp.comp ((continuous_value_parameter G i z).const_mul G.s)).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds

private def pinDensity {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (p : VectorGaussianSpace N k × Configuration N) : ℝ :=
  Real.exp (G.s * G.value ε 0 p.1 0) / G.rootNormalizer ε *
    (∏ j : Fin (k+1), Real.exp (G.scheme.m (j.val+1) *
      (G.value ε j.succ p.1 0 - G.value ε j.castSucc p.1 0))) *
    Real.exp (G.terminalEnergy ε p.2 p.1 - G.value ε (Fin.last (k+1)) p.1 0)

private theorem pinDensity_nonneg {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (hε : 0 < G.rootNormalizer ε) (p : VectorGaussianSpace N k × Configuration N) :
    0 ≤ pinDensity G ε p := by
  unfold pinDensity
  positivity

private theorem pinDensity_measurable {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) :
    Measurable (pinDensity G ε) := by
  apply measurable_from_prod_countable_left
  intro σ
  let v := continuous_value_space G ε
  have hT : Continuous (fun z => G.terminalEnergy ε σ z) := by
    simp_rw [← terminalLinear_apply G ε σ]
    exact (terminalLinear G ε σ).continuous
  have hprod : Continuous (fun z => ∏ j : Fin (k+1), Real.exp (G.scheme.m (j.val+1) *
      (G.value ε j.succ z 0 - G.value ε j.castSucc z 0))) :=
    continuous_finsetProd _ (fun j _ =>
      Real.continuous_exp.comp (((v j.succ).sub (v j.castSucc)).const_mul _))
  exact (((Real.continuous_exp.comp ((v 0).const_mul G.s)).div_const _).mul hprod |>.mul
    (Real.continuous_exp.comp (hT.sub (v (Fin.last (k+1)))))).measurable

private theorem pinDensity_tendsto {N k : ℕ} (G : FinitePinGrid N k)
    (h₀ : 0 < G.rootNormalizer 0) (p : VectorGaussianSpace N k × Configuration N) :
    Tendsto (fun ε => pinDensity G ε p) (𝓝[>] 0) (𝓝 (pinDensity G 0 p)) := by
  let v (i : Fin (k+2)) := continuous_value_parameter G i p.1
  have hT : Continuous (fun ε => G.terminalEnergy ε p.2 p.1) := by
    simp_rw [← terminalLinear_apply G _ p.2 p.1]
    exact (vectorTerminalLinear N G.β (1-G.ρ) p.2).continuous.comp
      (continuous_pinState G (Fin.last (k+1)) p.1)
  have hprod : Continuous (fun ε => ∏ j : Fin (k+1), Real.exp (G.scheme.m (j.val+1) *
      (G.value ε j.succ p.1 0 - G.value ε j.castSucc p.1 0))) :=
    continuous_finsetProd _ (fun j _ =>
      Real.continuous_exp.comp (((v j.succ).sub (v j.castSucc)).const_mul _))
  have hnum := Real.continuous_exp.comp ((v 0).const_mul G.s)
  have hterminal := Real.continuous_exp.comp (hT.sub (v (Fin.last (k+1))))
  exact ((hnum.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div
      (rootNormalizer_tendsto G) h₀.ne').mul
    (hprod.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) |>.mul
    (hterminal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)

private def markedBase (N k : ℕ) : Measure (VectorGaussianSpace N k × Configuration N) :=
  (SYK.standardGaussianMeasureOnEuclidean (VectorGaussianIndex N k)).prod Measure.count

private theorem markedIntegral_eq {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (hε : 0 < G.rootNormalizer ε) (f : VectorGaussianSpace N k × Configuration N → ℝ) :
    (∫ p, f p ∂G.markedLaw ε) = ∫ p, pinDensity G ε p * f p ∂markedBase N k := by
  change (∫ p, f p ∂(markedBase N k).withDensity (fun p => ENNReal.ofReal (pinDensity G ε p))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (pinDensity_measurable G ε).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (pinDensity_nonneg G ε hε _), smul_eq_mul]

private theorem pinDensity_mass {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (hε : 0 < G.rootNormalizer ε) (hprob : IsProbabilityMeasure (G.markedLaw ε)) :
    Integrable (pinDensity G ε) (markedBase N k) ∧ ∫ p, pinDensity G ε p ∂markedBase N k = 1 := by
  have hi : Integrable (fun _ => (1 : ℝ)) (G.markedLaw ε) := integrable_const 1
  change Integrable _ ((markedBase N k).withDensity (fun p => ENNReal.ofReal (pinDensity G ε p))) at hi
  rw [integrable_withDensity_iff_integrable_smul' (pinDensity_measurable G ε).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)] at hi
  have hm := markedIntegral_eq G ε hε (fun _ => 1)
  exact ⟨by simpa only [ENNReal.toReal_ofReal (pinDensity_nonneg G ε hε _), smul_eq_mul,
    mul_one] using hi, by simpa using hm.symm⟩

private theorem markedLimit {N k : ℕ} (G : FinitePinGrid N k)
    (h : FinitePinnedPosteriorLiftedFinitePosteriorStatement) (hN : 0 < N)
    (F : ℝ → VectorGaussianSpace N k × Configuration N → ℝ)
    (hF : ∀ ε, Measurable (F ε))
    (hB : ∃ C : ℝ, ∀ ε ∈ Icc 0 1, ∀ z, |F ε z| ≤ C)
    (hlim : ∀ z, Tendsto (fun ε => F ε z) (𝓝[>] 0) (𝓝 (F 0 z))) :
    Tendsto (fun ε => ∫ z, F ε z ∂G.markedLaw ε) (𝓝[>] 0) (𝓝 (∫ z, F 0 z ∂G.markedLaw 0)) := by
  obtain ⟨B, hB⟩ := hB
  have hroot ε (hε : 0 ≤ ε) := (h N k G hN ε hε).1
  have hmass ε (hε : 0 ≤ ε) := pinDensity_mass G ε (hroot ε hε) (h N k G hN ε hε).2.1
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 ≤ ε := eventually_pinInterval.mono fun _ hε => hε.1
  have hc := tendsto_densityIntegral (μ := markedBase N k) (l := 𝓝[>] (0 : ℝ))
    (pinDensity G) F (pinDensity G 0) (F 0) B (hmass 0 le_rfl).1
    (pinDensity_nonneg G 0 (hroot 0 le_rfl)) (hmass 0 le_rfl).2
    (he.mono fun ε hε => ⟨(hmass ε hε).1, pinDensity_nonneg G ε (hroot ε hε), (hmass ε hε).2⟩)
    hF (eventually_pinInterval.mono fun ε hε z => hB ε hε z)
    (pinDensity_tendsto G (hroot 0 le_rfl)) hlim
  rw [← markedIntegral_eq G 0 (hroot 0 le_rfl) (F 0)] at hc
  exact hc.congr' (he.mono fun ε hε => (markedIntegral_eq G ε (hroot ε hε) (F ε)).symm)

public theorem finitePinnedPosteriorBlockHessianCutoff_of_deps :
    SKUpper.FinitePinnedPosteriorLiftedFinitePosteriorStatement →
    SKUpper.FinitePinnedPosteriorBlockHessianCutoffStatement := by
  intro h N k G hN
  refine ⟨pinVariance G h hN, ?_, markedLimit G h hN⟩
  intro ε hε σ F z e hF
  obtain ⟨_, _, hs, _⟩ := h N k G hN ε hε.le
  obtain ⟨_, _, _, _, _, hco, _⟩ := hs σ
  exact pinBlock G ε σ F z e hco hF

end SKUpper
