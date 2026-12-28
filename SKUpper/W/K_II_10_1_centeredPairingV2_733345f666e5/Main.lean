module
public import SKUpper.Statements.II.MarkedLimit
public import SKUpper.Statements.II.UnaryPlantedGradientPriceV2
import QuantitativePaper.VectorEnergyIntegration
import QuantitativePaper.VectorFiniteScoreIntegral
import QuantitativePaper.VectorDyadicMovingHessianEnergy
import QuantitativePaper.VectorOverlapScoreRegularity
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set QuantitativePaper QuantitativeFollowup
open SpinGlass SpinGlass.Targets FourPapersCommon
open scoped ENNReal NNReal BigOperators Topology ContDiff Convolution MeasureTheory

namespace SKUpper

set_option maxHeartbeats 350000
set_option maxSynthPendingDepth 128

private theorem boundedJets_comp_of_bound {E : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : E → ℝ} {g : ℝ → ℝ} (hf : BoundedJets f)
    (hg : ContDiff ℝ ∞ g) (B : ℝ) (hb : ∀ x, |f x| ≤ B) : BoundedJets (g ∘ f) := by
  refine ⟨hg.comp hf.1, fun n => ?_⟩
  have hc (i : ℕ) : Continuous (fun y => ‖iteratedFDeriv ℝ i g y‖) :=
    ((hg.continuous_iteratedFDeriv (by simp))).norm
  choose C hC using fun i : ℕ => isCompact_Icc.exists_bound_of_continuousOn (hc i).continuousOn
  choose D hD hbD using hf.2
  let M : ℝ := ∑ i ∈ Finset.range (n + 1), max (C i) 0
  let N : ℝ := 1 + ∑ i ∈ Finset.range (n + 1), D i
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ => le_max_right _ _
  have hN : 1 ≤ N := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hD i)
  refine ⟨(n.factorial : ℝ) * M * N ^ n, by positivity, fun x => ?_⟩
  apply norm_iteratedFDeriv_comp_le hg hf.1 (by simp)
  · intro i hi
    have hc' := hC i (f x) (abs_le.mp (hb x))
    rw [Real.norm_of_nonneg (norm_nonneg _)] at hc'
    refine hc'.trans ?_
    exact (le_max_left _ _).trans (Finset.single_le_sum
      (fun j _ => le_max_right (C j) 0) (Finset.mem_range_succ_iff.mpr hi))
  · intro i hi hin
    refine (hbD i x).trans ?_
    have hiD : D i ≤ ∑ j ∈ Finset.range (n + 1), D j :=
      Finset.single_le_sum (fun j _ => hD j) (Finset.mem_range_succ_iff.mpr hin)
    exact (hiD.trans (by dsimp [N]; linarith)).trans (le_self_pow₀ hN (by omega))

private theorem gradient_real_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : ℝ → ℝ} {f : E → ℝ} (hg : Differentiable ℝ g)
    (hf : Differentiable ℝ f) (x : E) :
    gradient (g ∘ f) x = deriv g (f x) • gradient f x := by
  apply ext_inner_right ℝ
  intro v
  rw [real_inner_smul_left, inner_gradient_left, inner_gradient_left]
  exact congrArg (fun A : E →L[ℝ] ℝ => A v)
    (((hg (f x)).hasDerivAt.comp_hasFDerivAt x (hf x).hasFDerivAt).fderiv)

private theorem variance_tendsto_of_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : ℕ → Ω → ℝ} {f : Ω → ℝ} (hF : ∀ j, Measurable (F j))
    (hf : Measurable f) (B : ℝ) (hb : ∀ j x, ‖F j x‖ ≤ B) (hbf : ∀ x, ‖f x‖ ≤ B)
    (hlim : ∀ x, Tendsto (fun j => F j x) atTop (𝓝 (f x))) :
    Tendsto (fun j => variance (F j) P) atTop (𝓝 (variance f P)) := by
  have hm := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => B)
    (fun j => (hF j).aestronglyMeasurable) (integrable_const B)
    (fun j => .of_forall (hb j)) (.of_forall hlim)
  have hs := tendsto_integral_of_dominated_convergence (μ := P) (fun _ => B ^ 2)
    (fun j => ((hF j).pow_const 2).aestronglyMeasurable) (integrable_const (B ^ 2))
    (fun j => .of_forall fun x => by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hb j x) 2)
    (.of_forall fun x => (hlim x).pow 2)
  have hFL (j : ℕ) : MemLp (F j) 2 P :=
    MemLp.of_bound (hF j).aestronglyMeasurable B (.of_forall (hb j))
  have hfL : MemLp f 2 P := MemLp.of_bound hf.aestronglyMeasurable B (.of_forall hbf)
  simpa only [variance_eq_sub (hFL _), variance_eq_sub hfL, Pi.pow_apply] using hs.sub (hm.pow 2)

private def pinBump (j : ℕ) : ContDiffBump (0 : ℝ) :=
  ⟨1 / (2 * ((j : ℝ) + 1)), 1 / ((j : ℝ) + 1), by positivity, by
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    linarith [show (0 : ℝ) ≤ j by positivity]⟩

private theorem pin_smooth_approx (f : ℝ → ℝ) (L : ℝ≥0) (hl : LipschitzWith L f) :
    ∃ g : ℕ → ℝ → ℝ, (∀ j, ContDiff ℝ ∞ (g j)) ∧
      (∀ j, LipschitzWith L (g j)) ∧
      ∀ j x, ‖g j x - f x‖ ≤ (L : ℝ) / ((j : ℝ) + 1) := by
  refine ⟨fun j => (pinBump j).normed volume ⋆ f, ?_, ?_, ?_⟩
  · intro j
    exact (pinBump j).hasCompactSupport_normed.contDiff_convolution_left _
      (pinBump j).contDiff_normed hl.continuous.locallyIntegrable
  · intro j
    let φ := pinBump j
    have hφ : LocallyIntegrable (φ.normed volume) volume := φ.continuous_normed.locallyIntegrable
    have he := φ.hasCompactSupport_normed.convolutionExists_left_of_continuous_right
      (ContinuousLinearMap.lsmul ℝ ℝ) hφ hl.continuous
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist ((φ.normed volume ⋆ f) x) ((φ.normed volume ⋆ f) y) ≤ _
    have he' (z : ℝ) : Integrable (fun t => φ.normed volume t • f (z - t)) volume := he z
    rw [dist_eq_norm, convolution_lsmul, convolution_lsmul, ← integral_sub (he' x) (he' y)]
    refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ t, φ.normed volume t * ((L : ℝ) * dist x y) := by
        apply integral_mono ((he' x).sub (he' y)).norm
          ((φ.integrable_normed (μ := volume)).mul_const _)
        intro t
        change ‖φ.normed volume t • f (x - t) - φ.normed volume t • f (y - t)‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (φ.nonneg_normed (μ := volume) t)]
        apply mul_le_mul_of_nonneg_left _ (φ.nonneg_normed (μ := volume) t)
        simpa only [← dist_eq_norm, dist_sub_right] using hl.dist_le_mul (x - t) (y - t)
      _ = _ := by rw [integral_mul_const, φ.integral_normed, one_mul]
  · intro j x
    rw [← dist_eq_norm]
    apply (pinBump j).dist_normed_convolution_le hl.continuous.aestronglyMeasurable
    intro y hy
    exact (hl.dist_le_mul y x).trans
      (by
        have hy' : dist y x ≤ 1 / ((j : ℝ) + 1) := (Metric.mem_ball.mp hy).le
        rw [← mul_one_div]
        exact mul_le_mul_of_nonneg_left hy' L.2)

private theorem euclidean_score_bound {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (σ : Configuration n) (i : ℕ) (x : VectorGaussianSpace n k) :
    |vectorEuclideanOverlapScore s β t σ i x| ≤ 3/2 := by
  rw [vectorEuclideanOverlapScore_eq_normalized]
  apply normalizedSpinScore_bound
  exact fun l => vectorMagnetization_component_bound s β t _ _ _ l

private def euclidean_payoff {n k : ℕ} (s : RSBScheme k) (β t b : ℝ)
    (φ : vectorPosteriorFeatureIndex k → ℝ → ℝ)
    (σ : Configuration n) (x : VectorGaussianSpace n k) : ℝ :=
  ∑ i, vectorPosteriorFeatureWeight s b i *
    φ i (vectorEuclideanOverlapScore s β t σ (vectorPosteriorFeatureTime i) x)

private theorem euclidean_payoff_variance_smooth {n k : ℕ} (hn : 0 < n) (s : RSBScheme k)
    (β t b : ℝ) (hβ : β ≠ 0) (ht : t < 1) (hq : s.q 1 = 0) (hb : b ≤ s.m 1)
    (φ : vectorPosteriorFeatureIndex k → ℝ → ℝ) (L : vectorPosteriorFeatureIndex k → ℝ≥0)
    (hφ : ∀ i, ContDiff ℝ ∞ (φ i)) (hL : ∀ i, LipschitzWith (L i) (φ i)) :
    variance (fun p : VectorGaussianSpace n k × Configuration n =>
      euclidean_payoff s β t b φ p.2 p.1) (vectorEuclideanJointLaw s β t b) ≤
    ∫ p : VectorGaussianSpace n k × Configuration n,
      ((∑ i, vectorPosteriorFeatureWeight s b i * (L i : ℝ)^2 *
        vectorSpinHessianEnergy s β t (k+2-vectorPosteriorFeatureTime i) p.2
        (vectorEuclideanStateLinear s β t (vectorPosteriorFeatureTime i) p.1)) / (n : ℝ)^2)
        ∂vectorEuclideanJointLaw s β t b := by
  classical
  let w := vectorPosteriorFeatureWeight s b
  let I := vectorPosteriorFeatureIndex k
  let S (σ : Configuration n) (i : I) :=
    vectorEuclideanOverlapScore s β t σ (vectorPosteriorFeatureTime i)
  let F := euclidean_payoff (n := n) s β t b φ
  let E (σ : Configuration n) (i : I) (x : VectorGaussianSpace n k) :=
    vectorSpinHessianEnergy s β t (k+2-vectorPosteriorFeatureTime i) σ
      (vectorEuclideanStateLinear s β t (vectorPosteriorFeatureTime i) x)
  let G (σ : Configuration n) (x : VectorGaussianSpace n k) :=
    (∑ i, w i * (L i : ℝ)^2 * E σ i x) / (n : ℝ)^2
  have hJets (σ : Configuration n) (i : I) : BoundedJets (φ i ∘ S σ i) :=
    boundedJets_comp_of_bound (boundedJets_vectorEuclideanOverlapScore s β t σ _) (hφ i)
      (3/2) (euclidean_score_bound s β t σ _)
  have hF (σ : Configuration n) : BoundedJets (F σ) :=
    boundedJets_finite_sum Finset.univ _ fun i _ => (hJets σ i).const_mul (w i)
  have hGauge (η σ : Configuration n) (x : VectorGaussianSpace n k) :
      F σ (vectorGaussianGauge η x) = F (spinGauge η σ) x := by
    simp only [F, euclidean_payoff, vectorEuclideanOverlapScore_gauge]
  choose B hB hBound using fun σ => (hF σ).2 0
  have hVar (σ : Configuration n) :=
    variance_vectorEuclideanJointLaw_invariant s β t b hq F (fun τ => (hF τ).1.continuous)
      (∑ τ, B τ) (fun τ x => by
        have hx : |F τ x| ≤ B τ := by
          simpa only [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hBound τ x
        exact hx.trans (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ τ))) hGauge σ
  have hE (σ : Configuration n) (i : I) (x : VectorGaussianSpace n k) : 0 ≤ E σ i x :=
    vectorFieldHessian_quadratic_nonneg s β t _ _ _ _
  have hGi (σ : Configuration n) : Integrable (G σ) (vectorSpinPosteriorLaw s β t b σ) := by
    have : IsProbabilityMeasure (vectorSpinPosteriorLaw s β t b σ) :=
      vectorSpinPosteriorLaw_probability s β t b hq σ
    choose C hC hBound using fun i : I =>
      exists_vectorSpinHessianEnergy_bound (n := n) s β t (k+2-vectorPosteriorFeatureTime i)
    apply Integrable.div_const
    apply integrable_finsetSum
    intro i _
    apply Integrable.const_mul
    refine (integrable_const (C i)).mono'
      (((continuous_vectorSpinHessianEnergy s β t _ σ).comp
        (vectorEuclideanStateLinear s β t _).continuous).aestronglyMeasurable) (.of_forall fun x => ?_)
    simpa only [Real.norm_eq_abs] using hBound i σ (vectorEuclideanStateLinear s β t _ x)
  have hPoint (σ : Configuration n) (x : VectorGaussianSpace n k) :
      inner ℝ (gradient (F σ) x)
        (Ring.inverse (hessianOperator (vectorPosteriorPotential s β t b σ) x)
          (gradient (F σ) x)) ≤ G σ x := by
    let d := fun i : I => deriv (φ i) (S σ i x)
    have hgr : posteriorFeatureShift (vectorPosteriorFeatureHessian s β t x) w d
        (vectorPosteriorScoreShift s β t σ x) = (n : ℝ) • gradient (F σ) x := by
      have hd (i : I) : Differentiable ℝ (φ i ∘ S σ i) := (hJets σ i).1.differentiable (by simp)
      change _ = (n : ℝ) • gradient (fun y => ∑ i, w i * (φ i ∘ S σ i) y) x
      rw [gradient_finite_sum Finset.univ (fun i y => w i * (φ i ∘ S σ i) y)
        (fun i _ => (differentiable_const (c := w i)).mul (hd i)), Finset.smul_sum]
      have hcomp (i : I) :
          gradient (fun y => w i * (φ i ∘ S σ i) y) x =
            w i • (d i • gradient (S σ i) x) := by
        rw [gradient_const_mul _ (hd i), gradient_real_comp
          ((hφ i).differentiable (by simp))
          ((boundedJets_vectorEuclideanOverlapScore s β t σ (vectorPosteriorFeatureTime i)).1.differentiable
            (by simp))]
      simp_rw [hcomp]
      unfold posteriorFeatureShift
      have hs (i : I) : vectorPosteriorFeatureHessian s β t x i (vectorPosteriorScoreShift s β t σ x i) =
          (n : ℝ) • gradient (S σ i) x :=
        vectorEuclideanOverlapScore_hessian_shift_all hn s β t hβ ht σ (vectorPosteriorFeatureFinTime i) x
      simp_rw [hs]
      apply Finset.sum_congr rfl
      intro i _
      simp only [d, smul_smul]
      congr 1
      ring
    have hh := vectorPosteriorFeature_inverse_energy_le s β t b hb σ x d (vectorPosteriorScoreShift s β t σ x)
    rw [hgr] at hh
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at hh
    apply (le_div_iff₀ (show 0 < (n : ℝ)^2 by positivity)).mpr
    calc
      _ ≤ ∑ i, w i * (d i)^2 * inner ℝ (vectorPosteriorScoreShift s β t σ x i)
          (vectorPosteriorFeatureHessian s β t x i (vectorPosteriorScoreShift s β t σ x i)) := by
        convert hh using 1
        ring
      _ ≤ ∑ i, w i * (d i)^2 * E σ i x := by
        apply Finset.sum_le_sum
        intro i _
        exact mul_le_mul_of_nonneg_left
          (vectorEuclideanScoreShift_energy_le s β t hβ ht σ (vectorPosteriorFeatureFinTime i) x)
          (mul_nonneg (vectorPosteriorFeatureWeight_nonneg s b hb i) (sq_nonneg _))
      _ ≤ ∑ i, w i * (L i : ℝ)^2 * E σ i x := by
        apply Finset.sum_le_sum
        intro i _
        have hd' : |d i| ≤ (L i : ℝ) := norm_deriv_le_of_lipschitz (hL i)
        rw [← sq_abs (d i)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (abs_nonneg _) hd' 2) (vectorPosteriorFeatureWeight_nonneg s b hb i)) (hE σ i x)
  have hSlice (σ : Configuration n) :
      variance (fun p => F p.2 p.1) (vectorEuclideanJointLaw s β t b) ≤
        ∫ x, G σ x ∂vectorSpinPosteriorLaw s β t b σ := by
    rw [hVar σ]
    exact (vectorSpinPosterior_brascamp_lieb s β t b hq hb σ _ (hF σ)).trans
      (integral_mono (integrable_vectorSpinPosterior_inverse_energy s β t b hq hb σ _ (hF σ))
        (hGi σ) (hPoint σ))
  have hSum := integral_vectorEuclideanJointLaw_spin s β t b hq G hGi
  change variance (fun p => F p.2 p.1) (vectorEuclideanJointLaw s β t b) ≤
    ∫ p, G p.2 p.1 ∂vectorEuclideanJointLaw s β t b
  rw [hSum]
  let V := variance (fun p => F p.2 p.1) (vectorEuclideanJointLaw s β t b)
  calc
    V = ∑ σ : Configuration n, vectorSpinPosteriorMass s β t b σ * V := by
      rw [← Finset.sum_mul, vectorSpinPosteriorMass_sum s β t b hq, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun σ _ =>
      mul_le_mul_of_nonneg_left (hSlice σ) (vectorSpinPosteriorMass_pos s β t b hq σ).le

private theorem euclidean_payoff_variance {n k : ℕ} (hn : 0 < n) (s : RSBScheme k)
    (β t b : ℝ) (hβ : β ≠ 0) (ht : t < 1) (hq : s.q 1 = 0) (hb : b ≤ s.m 1)
    (φ : vectorPosteriorFeatureIndex k → ℝ → ℝ) (L : vectorPosteriorFeatureIndex k → ℝ≥0)
    (hL : ∀ i, LipschitzWith (L i) (φ i)) :
    variance (fun p : VectorGaussianSpace n k × Configuration n =>
      euclidean_payoff s β t b φ p.2 p.1) (vectorEuclideanJointLaw s β t b) ≤
    ∫ p : VectorGaussianSpace n k × Configuration n,
      ((∑ i, vectorPosteriorFeatureWeight s b i * (L i : ℝ)^2 *
        vectorSpinHessianEnergy s β t (k+2-vectorPosteriorFeatureTime i) p.2
        (vectorEuclideanStateLinear s β t (vectorPosteriorFeatureTime i) p.1)) / (n : ℝ)^2)
        ∂vectorEuclideanJointLaw s β t b := by
  classical
  choose g hdiff hlip herr using fun i => pin_smooth_approx (φ i) (L i) (hL i)
  let Φ j := fun i => g i j
  let F (χ : vectorPosteriorFeatureIndex k → ℝ → ℝ)
      (p : VectorGaussianSpace n k × Configuration n) := euclidean_payoff s β t b χ p.2 p.1
  have hm (χ : vectorPosteriorFeatureIndex k → ℝ → ℝ) (hc : ∀ i, Continuous (χ i)) :
      Measurable (F χ) := by
    apply measurable_from_prod_countable_left
    intro σ
    exact (continuous_finsetSum _ fun i _ => continuous_const.mul ((hc i).comp
      (boundedJets_vectorEuclideanOverlapScore s β t σ _).1.continuous)).measurable
  let C i := ‖φ i 0‖ + (L i : ℝ) * (3/2)
  have hC (i : vectorPosteriorFeatureIndex k) (x : ℝ) (hx : |x| ≤ 3/2) : ‖φ i x‖ ≤ C i := by
    have hd := (hL i).dist_le_mul x 0
    rw [dist_eq_norm, Real.dist_eq, sub_zero] at hd
    calc
      _ ≤ ‖φ i x - φ i 0‖ + ‖φ i 0‖ := norm_le_norm_sub_add _ _
      _ ≤ _ := (add_le_add (hd.trans (mul_le_mul_of_nonneg_left hx (L i).2)) le_rfl).trans_eq
        (add_comm _ _)
  let B := ∑ i, |vectorPosteriorFeatureWeight s b i| * (C i + (L i : ℝ))
  have hF (χ : vectorPosteriorFeatureIndex k → ℝ → ℝ)
      (hc : ∀ i x, |x| ≤ 3/2 → ‖χ i x‖ ≤ C i + (L i : ℝ))
      (p : VectorGaussianSpace n k × Configuration n) : ‖F χ p‖ ≤ B := by
    unfold F euclidean_payoff
    apply (norm_sum_le _ _).trans
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_mul, Real.norm_eq_abs (vectorPosteriorFeatureWeight _ _ _)]
    exact mul_le_mul_of_nonneg_left (hc i _ (euclidean_score_bound s β t p.2 _ p.1)) (abs_nonneg _)
  have hlim (p : VectorGaussianSpace n k × Configuration n) :
      Tendsto (fun j => F (Φ j) p) atTop (𝓝 (F φ p)) := by
    unfold F euclidean_payoff
    apply tendsto_finsetSum
    intro i _
    apply Tendsto.const_mul
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) (fun j => herr i j _) ?_
    simpa only [div_eq_mul_inv, mul_zero, one_mul] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (L i : ℝ)
  have : IsProbabilityMeasure (vectorEuclideanJointLaw (n := n) s β t b) :=
    vectorEuclideanJointLaw_probability s β t b
  have hv := variance_tendsto_of_bound (P := vectorEuclideanJointLaw (n := n) s β t b)
    (fun j => hm (Φ j) (fun i => (hdiff i j).continuous))
    (hm φ (fun i => (hL i).continuous)) B
    (fun j => hF (Φ j) fun i x hx => by
      have hj := herr i j x
      have hdiv : (L i : ℝ) / ((j : ℝ) + 1) ≤ (L i : ℝ) :=
        div_le_self (L i).2 (le_add_of_nonneg_left (Nat.cast_nonneg j))
      change ‖g i j x‖ ≤ C i + (L i : ℝ)
      exact (norm_le_norm_sub_add (g i j x) (φ i x)).trans
        ((add_le_add (hj.trans hdiv) (hC i x hx)).trans_eq (add_comm _ _)))
    (hF φ fun i x hx => (hC i x hx).trans (le_add_of_nonneg_right (L i).2)) hlim
  exact le_of_tendsto hv (.of_forall fun j =>
    euclidean_payoff_variance_smooth hn s β t b hβ ht hq hb (Φ j) L
      (fun i => hdiff i j) (fun i => hlip i j))

private def residualEnergy {n : ℕ} (m : Field n) (σ : Configuration n)
    (H : Field n →L[ℝ] Field n) : ℝ :=
  inner ℝ (spinVector σ - m) (H (spinVector σ - m))

private def finiteResidual {n k : ℕ} (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (q : Paper.Overlap) (p : VectorMarkedSample n) : ℝ :=
  let x := vectorFiniteState s β t ht (q : ℝ).toNNReal p.1
  residualEnergy (vectorFiniteTailGradient s β t q p.1.1 x) p.2
    (vectorFiniteTailHessian s β t q p.1.1 x)

private theorem finiteResidual_at_node {n k : ℕ} (s : RSBScheme k) (β t : ℝ) (ht : t ≤ 1)
    (i : ℕ) (hi : i ≤ k+2) (p : VectorMarkedSample n) :
    finiteResidual s β t ht ⟨s.q i, s.q_nonneg hi, s.q_le_one hi⟩ p =
      vectorSpinHessianEnergy s β t (k+2-i) p.2
        (p.1.1, vectorFiniteState s β t ht (s.q i).toNNReal p.1) := by
  dsimp only [finiteResidual, vectorFiniteTailHessian]
  rw [vectorFiniteTailGradient_at_node s β t i hi,
    vectorTailRecursion_at_node s β t i hi]
  rfl

private theorem finite_payoff_variance {n k : ℕ} (hn : 0 < n) (s : RSBScheme k)
    (β t b : ℝ) (hβ : β ≠ 0) (ht : t < 1) (hq : s.q 1 = 0) (hb : b ≤ s.m 1)
    (φ : vectorPosteriorFeatureIndex k → ℝ → ℝ) (L : vectorPosteriorFeatureIndex k → ℝ≥0)
    (hL : ∀ i, LipschitzWith (L i) (φ i)) :
    variance (fun p : VectorMarkedSample n => ∑ i,
      vectorPosteriorFeatureWeight s b i * φ i (vectorFiniteOverlapScore s β t ht.le
        (vectorProfileAtom s i) p)) (vectorFiniteSpinPathLaw s β t b ht.le) ≤
    ∫ p : VectorMarkedSample n,
      ((∑ i, vectorPosteriorFeatureWeight s b i * (L i : ℝ)^2 *
        finiteResidual s β t ht.le (vectorProfileAtom s i) p) / (n : ℝ)^2)
        ∂vectorFiniteSpinPathLaw s β t b ht.le := by
  let W := vectorPosteriorFeatureWeight s b
  let I := vectorPosteriorFeatureIndex k
  let H := FiniteHistory (VectorState n) (k+2) × Configuration n
  let iTime := @vectorPosteriorFeatureTime k
  let F (p : H) := ∑ i, W i * φ i (vectorHistoryScore s β t (iTime i) p)
  let E (i : I) (p : H) :=
    vectorSpinHessianEnergy s β t (k+2-iTime i) p.2 (p.1 (Fin.ofNat (k+3) (iTime i)))
  let G (p : H) := (∑ i, W i * (L i : ℝ)^2 * E i p) / (n : ℝ)^2
  have hFm : Measurable F := Finset.measurable_sum _ fun i _ => measurable_const.mul
      ((hL i).continuous.measurable.comp (measurable_vectorHistoryScore s β t (iTime i)))
  have hEm (i : I) : Measurable (E i) := by
    apply measurable_from_prod_countable_left
    intro σ
    exact ((continuous_vectorSpinHessianEnergy s β t (k+2-iTime i) σ).comp
      (continuous_apply (Fin.ofNat (k+3) (iTime i)))).measurable
  have hGm : Measurable G :=
    (Finset.measurable_sum _ fun i _ => (hEm i).const_mul _).div_const _
  have hi (i : I) : iTime i ≤ k+2 := by cases i <;> simp [iTime, vectorPosteriorFeatureTime]
  have hFE (p : VectorGaussianSpace n k × Configuration n) :
      F (vectorEuclideanJointMap s β t p) = euclidean_payoff s β t b φ p.2 p.1 := by
    simp only [F, euclidean_payoff, W, iTime, vectorHistoryScore_euclidean]
  have hFF (p : VectorMarkedSample n) :
      F (vectorFiniteHistory s β t ht.le (k+2) p.1,p.2) =
        ∑ i, W i * φ i (vectorFiniteOverlapScore s β t ht.le (vectorProfileAtom s i) p) := by
    simp only [F, vectorHistoryScore_finite s β t ht.le _ (hi _)]
    rfl
  have hGE (p : VectorGaussianSpace n k × Configuration n) :
      G (vectorEuclideanJointMap s β t p) =
      (∑ i, W i * (L i : ℝ)^2 *
        vectorSpinHessianEnergy s β t (k+2-vectorPosteriorFeatureTime i) p.2
        (vectorEuclideanStateLinear s β t (vectorPosteriorFeatureTime i) p.1)) / (n : ℝ)^2 := by
    simp only [G, E, iTime, vectorEuclideanStateLinear_apply]
    rfl
  have hEF (p : VectorMarkedSample n) (i : I) :
      E i (vectorFiniteHistory s β t ht.le (k+2) p.1,p.2) =
        finiteResidual s β t ht.le (vectorProfileAtom s i) p := by
    have he : (Fin.ofNat (k+3) (iTime i)).val = iTime i :=
      Nat.mod_eq_of_lt (by have := hi i; omega)
    rw [show vectorProfileAtom s i = ⟨s.q (iTime i), s.q_nonneg (hi i), s.q_le_one (hi i)⟩ from rfl,
      finiteResidual_at_node s β t ht.le (iTime i) (hi i)]
    unfold E vectorFiniteHistory historySample vectorFiniteJointState
    simp only [he]
  have hGF (p : VectorMarkedSample n) :
      G (vectorFiniteHistory s β t ht.le (k+2) p.1,p.2) =
      (∑ i, W i * (L i : ℝ)^2 * finiteResidual s β t ht.le (vectorProfileAtom s i) p) /
        (n : ℝ)^2 := by simp only [G, hEF]
  have hff := funext hFF
  have hgf := funext hGF
  rw [← hff, ← hgf]
  rw [variance_vectorFiniteSpinPathLaw_history s β t b hβ ht F hFm,
    integral_vectorFiniteSpinPathLaw_history s β t b hβ ht G hGm,
    ← variance_vectorEuclideanJointLaw_history s β t b F hFm,
    ← integral_vectorEuclideanJointLaw_history s β t b G hGm]
  simp_rw [hFE, hGE]
  exact euclidean_payoff_variance hn s β t b hβ ht hq hb φ L hL

private theorem signedIntegral_density {X : Type} [MeasurableSpace X] (Λ : SignedMeasure X)
    (μ : Measure X) [IsFiniteMeasure μ] (h : Λ.totalVariation ≪ μ) (f : X → ℝ)
    (hi : Integrable f Λ.totalVariation) :
    signedIntegral Λ f = ∫ q, Λ.rnDeriv μ q * f q ∂μ := by
  let pos := Λ.toJordanDecomposition.posPart
  let neg := Λ.toJordanDecomposition.negPart
  have hp : pos ≪ μ := Measure.AbsolutelyContinuous.mk fun s _ hs => by
    have hh : Λ.totalVariation s = 0 := h hs
    rw [SignedMeasure.totalVariation, Measure.add_apply] at hh
    exact (add_eq_zero.mp hh).1
  have hn : neg ≪ μ := Measure.AbsolutelyContinuous.mk fun s _ hs => by
    have hh : Λ.totalVariation s = 0 := h hs
    rw [SignedMeasure.totalVariation, Measure.add_apply] at hh
    exact (add_eq_zero.mp hh).2
  have hp' : Integrable f pos := hi.mono_measure (Measure.le_add_right le_rfl)
  have hn' : Integrable f neg := hi.mono_measure (Measure.le_add_left le_rfl)
  have hpI : Integrable (fun q => (pos.rnDeriv μ q).toReal * f q) μ := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ hp] at hp'
    exact (integrable_withDensity_iff_integrable_smul₀'
      (Measure.measurable_rnDeriv _ _).aemeasurable (Measure.rnDeriv_lt_top _ _)).mp hp'
  have hnI : Integrable (fun q => (neg.rnDeriv μ q).toReal * f q) μ := by
    rw [← Measure.withDensity_rnDeriv_eq _ _ hn] at hn'
    exact (integrable_withDensity_iff_integrable_smul₀'
      (Measure.measurable_rnDeriv _ _).aemeasurable (Measure.rnDeriv_lt_top _ _)).mp hn'
  have hInt (ν : Measure X) [IsFiniteMeasure ν] (hν : ν ≪ μ) :
      (∫ q, f q ∂ν) = ∫ q, (ν.rnDeriv μ q).toReal * f q ∂μ := by
    calc
      _ = ∫ q, f q ∂μ.withDensity (ν.rnDeriv μ) := by rw [Measure.withDensity_rnDeriv_eq _ _ hν]
      _ = _ := integral_withDensity_eq_integral_toReal_smul
        (Measure.measurable_rnDeriv ν μ) (Measure.rnDeriv_lt_top ν μ) f
  change (∫ q, f q ∂pos) - (∫ q, f q ∂neg) = _
  rw [hInt pos hp, hInt neg hn, ← integral_sub hpI hnI]
  congr 1
  funext q
  simp only [SignedMeasure.rnDeriv_def, sub_mul, pos, neg]

private theorem norm_signed_density_le {X : Type*} [MeasurableSpace X] (Λ : SignedMeasure X)
    (μ : Measure X) [IsFiniteMeasure μ] :
    ∀ᵐ q ∂μ, ‖Λ.rnDeriv μ q‖ ≤ (Λ.totalVariation.rnDeriv μ q).toReal := by
  let pos := Λ.toJordanDecomposition.posPart
  let neg := Λ.toJordanDecomposition.negPart
  filter_upwards [Measure.rnDeriv_add pos neg μ, Measure.rnDeriv_lt_top pos μ,
    Measure.rnDeriv_lt_top neg μ] with q hadd hp hn
  change (pos + neg).rnDeriv μ q = pos.rnDeriv μ q + neg.rnDeriv μ q at hadd
  change ‖(pos.rnDeriv μ q).toReal - (neg.rnDeriv μ q).toReal‖ ≤ ((pos + neg).rnDeriv μ q).toReal
  rw [hadd, ENNReal.toReal_add hp.ne hn.ne, Real.norm_eq_abs]
  exact (abs_sub _ _).trans_eq (by rw [abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg ENNReal.toReal_nonneg])

private def gridFeature (m : ℕ) (q : Level) : vectorPosteriorFeatureIndex (m+1) :=
  finSuccEquiv (m+1) (Paper.parisiGridIndex m q)

private theorem grid_atom_eq (μ : Paper.ParisiMeasure) (m : ℕ)
    (i : vectorPosteriorFeatureIndex (m+1)) :
    vectorProfileAtom (Paper.parisiGridRSBScheme μ m) i =
      Paper.parisiGridPoint m ((finSuccEquiv (m+1)).symm i) := by
  apply Subtype.ext
  cases i with
  | none =>
    rw [finSuccEquiv_symm_none]
    simp [vectorProfileAtom, vectorPosteriorFeatureTime, Paper.parisiGridPoint, Paper.parisiGridRSBScheme]
  | some i =>
    rw [finSuccEquiv_symm_some]
    change ((min (i.val + 2 - 1) (m + 1) : ℕ) : ℝ) / (m + 1 : ℕ) =
      (i.succ : ℝ) / (m+1 : ℕ)
    rw [min_eq_left (by have := i.isLt; omega)]
    norm_num [Fin.val_succ]

private theorem grid_round_eq (μ : Paper.ParisiMeasure) (m : ℕ) (q : Level) :
    Paper.parisiGridRound m q = vectorProfileAtom (Paper.parisiGridRSBScheme μ m) (gridFeature m q) := by
  rw [grid_atom_eq]
  simp [gridFeature, Paper.parisiGridRound]

private theorem grid_atom_injective (μ : Paper.ParisiMeasure) (m : ℕ) :
    Function.Injective (vectorProfileAtom (Paper.parisiGridRSBScheme μ m)) := by
  intro i j h
  rw [grid_atom_eq, grid_atom_eq] at h
  apply (finSuccEquiv (m+1)).symm.injective
  apply Fin.ext
  have he := congrArg Subtype.val h
  change (((finSuccEquiv (m+1)).symm i).val : ℝ) / (m+1 : ℕ) =
    (((finSuccEquiv (m+1)).symm j).val : ℝ) / (m+1 : ℕ) at he
  have hden : (((m+1 : ℕ) : ℝ)) ≠ 0 := by positivity
  have hh := (div_left_inj' hden).mp he
  exact_mod_cast hh

private theorem grid_cell_mass (μ : Paper.ParisiMeasure) (b : ℝ) (hb : b ∈ Icc (0:ℝ) 1)
    (hμ : μ ∈ scalarFloor b) (m : ℕ)
    (i : vectorPosteriorFeatureIndex (m+1)) :
    (parisiFreeMeasure μ b).real {q | gridFeature m q = i} =
      vectorPosteriorFeatureWeight (Paper.parisiGridRSBScheme μ m) b i := by
  classical
  let s := Paper.parisiGridRSBScheme μ m
  let A := vectorProfileAtom s
  let w := vectorPosteriorFeatureWeight s b
  have hfloor := parisiGridRSBScheme_floor μ b hμ m
  have hzero : s.q 1 = 0 := Paper.parisiGridSchemeOverlap_one m
  have hcell : {q | gridFeature m q = i} = (Paper.parisiGridRound m) ⁻¹' {A i} := by
    ext q
    rw [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff, grid_round_eq μ m q]
    exact (grid_atom_injective μ m).eq_iff.symm
  rw [hcell, measureReal_def, ← Measure.map_apply (Paper.measurable_parisiGridRound m)
    (measurableSet_singleton (A i)), parisiFreeMeasure_grid_map μ b hb hμ,
    ← FRSB.parisiSchemeMeasure_grid_eq, ← vectorProfileFreeMeasure_eq_actual_free s b hb.1 hfloor hzero]
  change (vectorProfileFreeMeasure s b {A i}).toReal = w i
  rw [vectorProfileFreeMeasure, Measure.finsetSum_apply _ _ {A i},
    Finset.sum_eq_single i]
  · simpa [w, A, Measure.smul_apply, Measure.dirac_apply'] using
      vectorPosteriorFeatureWeight_nonneg s b hfloor i
  · intro j _ hj
    have hne : A j ∉ ({A i} : Set Level) := fun h => hj (grid_atom_injective μ m h)
    simp [A, Measure.smul_apply, Measure.dirac_apply', hne]
  · simp

private theorem grid_cell_measurable (ν : Paper.ParisiMeasure) (m : ℕ)
    (i : vectorPosteriorFeatureIndex (m+1)) : MeasurableSet {q | gridFeature m q = i} := by
  have he : {q | gridFeature m q = i} =
      Paper.parisiGridRound m ⁻¹' {vectorProfileAtom (Paper.parisiGridRSBScheme ν m) i} := by
    ext q
    simpa only [mem_ofPred_eq, mem_preimage, mem_singleton_iff, grid_round_eq ν m q] using
      ((grid_atom_injective ν m).eq_iff (a := gridFeature m q) (b := i)).symm
  rw [he]
  exact (Paper.measurable_parisiGridRound m) (measurableSet_singleton _)

private theorem grid_cells_integral (ν : Paper.ParisiMeasure) (m : ℕ) {f : Level → ℝ} {μ : Measure Level}
    (hf : Integrable f μ) :
    (∫ q, f q ∂μ) = ∑ i, ∫ q in {q | gridFeature m q = i}, f q ∂μ := by
  let C := fun i => {q : Level | gridFeature m q = i}
  have hd : Pairwise (fun i j => Disjoint (C i) (C j)) := fun i j hij =>
    Set.disjoint_left.mpr fun q (hqi : gridFeature m q = i) (hqj : gridFeature m q = j) =>
      hij (hqi.symm.trans hqj)
  have hu : ⋃ i, C i = univ := by
    ext q
    exact ⟨fun _ => mem_univ _, fun _ => mem_iUnion.mpr ⟨gridFeature m q, rfl⟩⟩
  rw [← setIntegral_univ, ← hu]
  exact integral_iUnion_fintype (grid_cell_measurable ν m) hd (fun _ => hf.integrableOn)

private theorem measurable_residualEnergy {X : Type*} [MeasurableSpace X] {n : ℕ}
    {m : X → Field n} {σ : X → Configuration n} {H : X → Field n →L[ℝ] Field n}
    (hm : Measurable m) (hσ : Measurable σ)
    (hH : ∀ i j, Measurable (fun x => (H x (EuclideanSpace.single j 1)) i)) :
    Measurable (fun x => residualEnergy (m x) (σ x) (H x)) := by
  simp only [residualEnergy, euclidean_clm_quadratic_eq_sum]
  have hr (i : Fin n) : Measurable (fun x => (spinVector (σ x) - m x) i) :=
    (EuclideanSpace.proj i).continuous.measurable.comp
      (((measurable_of_finite (spinVector (n := n))).comp hσ).sub hm)
  exact Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => ((hH i j).mul (hr i)).mul (hr j)

private theorem residualEnergy_bound {n : ℕ} {m : Field n} (σ : Configuration n)
    {H : Field n →L[ℝ] Field n} (hm : ∀ i, |m i| ≤ 1) (hH : ‖H‖ ≤ (n : ℝ)) :
    ‖residualEnergy m σ H‖ ≤ 4 * (n : ℝ)^2 := by
  have hN : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hnorm : ‖m‖ ≤ Real.sqrt (n : ℝ) := by
    rw [← Real.sqrt_sq (norm_nonneg m)]
    exact Real.sqrt_le_sqrt (norm_sq_le_dimension_of_components m hm)
  have hR : ‖spinVector σ - m‖ ≤ 2 * Real.sqrt (n : ℝ) :=
    (norm_sub_le _ _).trans (by rw [norm_spinVector]; linarith)
  let v := spinVector σ - m
  change |inner ℝ v (H v)| ≤ _
  calc
    _ ≤ ‖v‖ * ‖H v‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖H‖ * ‖v‖) := mul_le_mul_of_nonneg_left (H.le_opNorm _) (norm_nonneg _)
    _ = ‖H‖ * ‖v‖^2 := by ring
    _ ≤ (n : ℝ) * (2 * Real.sqrt (n : ℝ))^2 :=
      mul_le_mul hH (pow_le_pow_left₀ (norm_nonneg _) hR 2) (sq_nonneg _) hN
    _ = _ := by rw [mul_pow, Real.sq_sqrt hN]; ring

private theorem measurable_finiteResidual_node {n k : ℕ} (s : RSBScheme k) (β t : ℝ)
    (ht : t ≤ 1) (i : ℕ) (hi : i ≤ k+2) :
    Measurable (finiteResidual (n := n) s β t ht ⟨s.q i, s.q_nonneg hi, s.q_le_one hi⟩) := by
  apply measurable_from_prod_countable_left
  intro σ
  have h := ((continuous_vectorSpinHessianEnergy s β t (k+2-i) σ).measurable.comp
    (measurable_vectorFiniteJointState (n := n) s β t ht (s.q i).toNNReal))
  have he : (fun w : VectorDisorderBrownianSample n =>
      finiteResidual s β t ht ⟨s.q i, s.q_nonneg hi, s.q_le_one hi⟩ (w,σ)) =
      fun w => vectorSpinHessianEnergy s β t (k+2-i) σ
        (w.1, vectorFiniteState s β t ht (s.q i).toNNReal w) :=
    funext fun w => finiteResidual_at_node s β t ht i hi (w,σ)
  rw [he]
  exact h

private def physicalResidual (D : Trial) (q : Level) (z : Sample D) : ℝ :=
  residualEnergy (spinMean D q z.1) z.2
    (vectorMeasureHessianProcess D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1)

private theorem physicalResidual_bound (D : Trial) (q : Level) (z : Sample D) :
    ‖physicalResidual D q z‖ ≤ 4 * (D.N : ℝ)^2 :=
  residualEnergy_bound z.2
    (vectorMeasureSpinMean_component_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1)
    (norm_vectorMeasureHessianProcess_le D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1)

private def dyadicResidual (D : Trial) (j : ℕ) (q : Level) (z : Sample D) : ℝ :=
  finiteResidual (Paper.parisiGridRSBScheme D.profile.val (vectorDyadicIndex j)) D.β (oldTime D)
    (oldTimeBound D) (Paper.parisiGridRound (vectorDyadicIndex j) q) z

private theorem measurable_dyadicResidual (D : Trial) (j : ℕ) :
    Measurable (fun z : Level × Sample D => dyadicResidual D j z.1 z.2) := by
  classical
  let m := vectorDyadicIndex j
  let s := Paper.parisiGridRSBScheme D.profile.val m
  let I := vectorPosteriorFeatureIndex (m+1)
  let R (i : I) := finiteResidual (n := D.N) s D.β (oldTime D) (oldTimeBound D) (vectorProfileAtom s i)
  let T (i : I) : Set (Level × Sample D) := {z | gridFeature m z.1 = i}
  have hR (i : I) : Measurable (R i) := by
    have hi : vectorPosteriorFeatureTime i ≤ (m+1)+2 := by
      cases i <;> simp [vectorPosteriorFeatureTime]
    exact measurable_finiteResidual_node s _ _ _ _ hi
  have hT (i : I) : MeasurableSet (T i) := measurable_fst (grid_cell_measurable D.profile.val m i)
  have h : Measurable (fun z : Level × Sample D =>
      ∑ i, (T i).indicator (fun p => R i p.2) z) :=
    Finset.measurable_sum _ fun i _ => ((hR i).comp measurable_snd).indicator (hT i)
  convert h using 1
  funext z
  rw [Finset.sum_eq_single (gridFeature m z.1)]
  · rw [indicator_of_mem (show z ∈ T (gridFeature m z.1) from rfl)]
    unfold dyadicResidual R
    rw [grid_round_eq]
  · intro i _ hi
    have hnot : z ∉ T i := fun (hz : gridFeature m z.1 = i) => hi hz.symm
    rw [indicator_of_notMem hnot]
  · simp

private theorem dyadicResidual_bound (D : Trial) (j : ℕ) (q : Level) (z : Sample D) :
    ‖dyadicResidual D j q z‖ ≤ 4 * (D.N : ℝ)^2 :=
  residualEnergy_bound z.2
    (vectorDyadicSpinMean_component_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q j z.1)
    (norm_vectorFiniteTailHessian_le _ _ _ _ z.1.1 _)

private theorem tendsto_dyadicResidual (D : Trial) (q : Level) (z : Sample D) :
    Tendsto (fun j => dyadicResidual D j q z) atTop (𝓝 (physicalResidual D q z)) := by
  have hR := tendsto_const_nhds (x := spinVector z.2) |>.sub
    (tendsto_vectorDyadicSpinMean D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1)
  have hH := tendsto_vectorDyadicMovingHessian D.profile.val D.β (oldTime D) (oldTimeBound D) q z.1
  have hcont : Continuous (fun p : (Field D.N →L[ℝ] Field D.N) × Field D.N => p.1 p.2) :=
    continuous_fst.clm_apply continuous_snd
  exact hR.inner ((hcont.tendsto _).comp (hH.prodMk_nhds hR))

private theorem measurable_physicalResidual (D : Trial) :
    Measurable (fun z : Level × Sample D => physicalResidual D z.1 z.2) :=
  measurable_of_tendsto_metrizable (measurable_dyadicResidual D)
    (tendsto_pi_nhds.mpr fun z => tendsto_dyadicResidual D z.1 z.2)

private theorem averaged_density_sq_le {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (d : X → ℝ) (hd : Integrable d μ) (hd₂ : Integrable (fun x => d x ^ 2) μ)
    (hd₀ : ∀ x, 0 ≤ d x) :
    μ.real univ * ((∫ x, d x ∂μ) / μ.real univ)^2 ≤ ∫ x, d x ^ 2 ∂μ := by
  by_cases hz : μ = 0
  · simp [hz]
  have : NeZero μ := ⟨hz⟩
  have hpos : 0 < μ.real univ := measureReal_univ_pos
  have h := (convexOn_pow (𝕜 := ℝ) 2).map_average_le
    (continuous_id.pow 2).continuousOn isClosed_Ici (.of_forall hd₀) hd hd₂
  simp only [average_eq, smul_eq_mul] at h
  rw [div_eq_inv_mul]
  exact (le_div_iff₀' hpos).mp (by simpa only [div_eq_inv_mul] using h)

private theorem integrable_density_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {κ f : X → ℝ} (hκ : Integrable κ μ) (hf : Measurable f) (B : ℝ) (hB : ∀ q, ‖f q‖ ≤ B) :
    Integrable (fun q => κ q * f q) μ :=
  (hκ.norm.mul_const B).mono' (hκ.aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (.of_forall fun q => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hB q) (norm_nonneg _))

private theorem pinTest_bound_at (D : Trial) {Λ : SignedMeasure Level} {a : ℝ≥0}
    {Ψ : Level × (ℝ × ℝ) → ℝ} (hΨ : AnchoredPinTest Λ.totalVariation a Ψ)
    (hzero : ∀ q, Ψ (q, (0, 0)) = 0) (q : Level) (x : ℝ) :
    ‖Ψ (q, (2*x - expectedSelfOverlap D q, 0))‖ ≤ (a : ℝ) * (2*‖x‖ + 1) := by
  have hh := (hΨ.1 q 0).dist_le_mul (2*x - expectedSelfOverlap D q) 0
  simp only [hzero q, Real.dist_eq, sub_zero, ← Real.norm_eq_abs] at hh
  apply hh.trans
  apply mul_le_mul_of_nonneg_left _ a.2
  have hm : 0 ≤ expectedSelfOverlap D q ∧ expectedSelfOverlap D q ≤ 1 :=
    vectorMeanOverlap_nonneg_le_one (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  exact (norm_sub_le _ _).trans (by
    rw [norm_mul, Real.norm_of_nonneg (by norm_num : 0 ≤ (2:ℝ)), Real.norm_of_nonneg hm.1]
    linarith [hm.2])

private theorem dyadic_payoff_bound (D : Trial) (ht : oldTime D < 1)
    (κ d : Level → ℝ) (hκ : Measurable κ) (hd : Integrable d (freeMeasure D))
    (hd₂ : Integrable (fun q => d q ^ 2) (freeMeasure D)) (hd₀ : ∀ q, 0 ≤ d q)
    (hκd : ∀ᵐ q ∂freeMeasure D, ‖κ q‖ ≤ d q)
    (A : Level × ℝ → ℝ) (hA : Measurable A) (ℓ : ℝ≥0)
    (hl : ∀ q, LipschitzWith ℓ (fun x => A (q, x)))
    (C : ℝ) (hC : ∀ q x, ‖A (q, x)‖ ≤ C * (‖x‖ + 1)) (j : ℕ) :
    let P := vectorFiniteSpinPathLaw (n := D.N)
      (Paper.parisiGridRSBScheme D.profile.val (vectorDyadicIndex j)) D.β (oldTime D) D.s ht.le
    variance (fun z : Sample D => ∫ q, κ q * A (q, vectorDyadicOverlapScore
      D.profile.val D.β (oldTime D) (oldTimeBound D) q j z) ∂freeMeasure D) P ≤
    (ℓ : ℝ)^2 / (D.N : ℝ)^2 *
      ∫ q, d q ^ 2 * (∫ z, dyadicResidual D j q z ∂P) ∂freeMeasure D := by
  classical
  intro P
  let μ := freeMeasure D
  have : IsFiniteMeasure μ := parisiFreeMeasure_finite D.profile.val D.s
  let m := vectorDyadicIndex j
  let s := Paper.parisiGridRSBScheme D.profile.val m
  let I := vectorPosteriorFeatureIndex (m+1)
  let w := vectorPosteriorFeatureWeight s D.s
  let u := vectorProfileAtom s
  let T (i : I) : Set Level := {q | gridFeature m q = i}
  let S (i : I) (p : Sample D) :=
    vectorFiniteOverlapScore s D.β (oldTime D) ht.le (u i) p
  let R (i : I) (p : Sample D) := finiteResidual s D.β (oldTime D) ht.le (u i) p
  let X (q : Level) (p : Sample D) :=
    vectorDyadicOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D) q j p
  let Y (q : Level) (p : Sample D) := dyadicResidual D j q p
  have hfloor : D.s ≤ s.m 1 := parisiGridRSBScheme_floor D.profile.val D.s D.profile.property m
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, by linarith [D.floorRange.2]⟩
  have hT (i : I) : MeasurableSet (T i) := grid_cell_measurable D.profile.val m i
  have hw (i : I) : (μ.restrict (T i)).real univ = w i := by
    rw [measureReal_restrict_apply MeasurableSet.univ, univ_inter]
    exact grid_cell_mass D.profile.val D.s hs D.profile.property m i
  have hX {i : I} {q : Level} (hq : q ∈ T i) (p : Sample D) : X q p = S i p := by
    have he := grid_round_eq D.profile.val m q
    change gridFeature m q = i at hq
    rw [hq] at he
    change vectorFiniteOverlapScore s D.β (oldTime D) ht.le (Paper.parisiGridRound m q) p = _
    rw [he]
  have hY {i : I} {q : Level} (hq : q ∈ T i) (p : Sample D) : Y q p = R i p := by
    have he := grid_round_eq D.profile.val m q
    change gridFeature m q = i at hq
    rw [hq] at he
    change finiteResidual s D.β (oldTime D) ht.le (Paper.parisiGridRound m q) p = _
    rw [he]
  have hki : Integrable κ μ := hd.mono' hκ.aestronglyMeasurable hκd
  have hAi (x : ℝ) : Integrable (fun q => κ q * A (q,x)) μ :=
    integrable_density_mul hki (hA.comp (measurable_id.prodMk measurable_const)) _ (fun q => hC q x)
  let φ (i : I) (x : ℝ) := (∫ q in T i, κ q * A (q,x) ∂μ) / w i
  let c (i : I) := (∫ q in T i, d q ∂μ) / w i
  have hc (i : I) : 0 ≤ c i :=
    div_nonneg (integral_nonneg hd₀) (vectorPosteriorFeatureWeight_nonneg s D.s hfloor i)
  let L (i : I) := Real.toNNReal ((ℓ : ℝ) * c i)
  have hL (i : I) : (L i : ℝ) = (ℓ : ℝ) * c i :=
    Real.coe_toNNReal _ (mul_nonneg ℓ.2 (hc i))
  have hLip (i : I) : LipschitzWith (L i) (φ i) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have he : φ i x - φ i y = (∫ q in T i, κ q * (A (q,x) - A (q,y)) ∂μ) / w i := by
      simp only [φ, ← sub_div, ← integral_sub (hAi x).integrableOn (hAi y).integrableOn, mul_sub]
    have hi : Integrable (fun q => κ q * (A (q,x) - A (q,y))) (μ.restrict (T i)) := by
      simp only [mul_sub]
      exact ((hAi x).sub' (hAi y)).integrableOn
    have hM := integral_mono_ae hi.norm
      (hd.integrableOn.const_mul ((ℓ : ℝ) * dist x y)) (by
        filter_upwards [ae_restrict_of_ae hκd] with q hq
        rw [norm_mul, ← dist_eq_norm]
        have hmul := mul_le_mul hq ((hl q).dist_le_mul x y) (dist_nonneg (x := A (q,x))) (hd₀ q)
        exact hmul.trans_eq (mul_comm _ _))
    rw [dist_eq_norm, he, norm_div, Real.norm_of_nonneg (vectorPosteriorFeatureWeight_nonneg s D.s hfloor i),
      hL]
    calc
      _ ≤ ((ℓ : ℝ) * dist x y * ∫ q in T i, d q ∂μ) / w i := by
        rw [← integral_const_mul]
        exact div_le_div_of_nonneg_right ((norm_integral_le_integral_norm _).trans hM)
          (vectorPosteriorFeatureWeight_nonneg s D.s hfloor i)
      _ = _ := by unfold c; ring
  have hJ (i : I) : w i * (L i : ℝ)^2 ≤ (ℓ : ℝ)^2 * ∫ q in T i, d q ^ 2 ∂μ := by
    have hh := averaged_density_sq_le (μ.restrict (T i)) d hd.integrableOn hd₂.integrableOn hd₀
    rw [hw] at hh
    rw [hL, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  have hF (p : Sample D) : (∫ q, κ q * A (q,X q p) ∂μ) = ∑ i, w i * φ i (S i p) := by
    have hXm : Measurable (fun q => X q p) :=
      Measurable.of_uncurry_right (y := p) (f := X)
        (measurable_uncurry_vectorDyadicOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D) j)
    have hi : Integrable (fun q => κ q * A (q,X q p)) μ := by
      apply integrable_density_mul hki (hA.comp (measurable_id.prodMk hXm)) (C * (3/2+1))
      intro q
      have hb : ‖X q p‖ ≤ 3/2 := vectorDyadicOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q j p
      have hC₀ : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC q 0)
      exact (hC q _).trans (mul_le_mul_of_nonneg_left (by linarith) hC₀)
    rw [grid_cells_integral D.profile.val m hi]
    apply Finset.sum_congr rfl
    intro i _
    have hn : (∫ q in T i, κ q * A (q,X q p) ∂μ) = ∫ q in T i, κ q * A (q,S i p) ∂μ :=
      setIntegral_congr_fun (hT i) (fun q hq => by rw [hX hq])
    rw [hn]
    by_cases hw0 : w i = 0
    · have hnull : μ.restrict (T i) = 0 := by
        rw [← Measure.measure_univ_eq_zero,
          ← measureReal_eq_zero_iff (measure_ne_top (μ.restrict (T i)) univ), hw, hw0]
      simp [φ, hnull, hw0]
    · exact (mul_div_cancel₀ _ hw0).symm
  have hin : MeasureTheory.IsProbabilityMeasure P :=
    vectorFiniteSpinPathLaw_probability s D.β (oldTime D) D.s ht.le
  have htime (i : I) : vectorPosteriorFeatureTime i ≤ (m+1)+2 := by
    cases i <;> simp [vectorPosteriorFeatureTime]
  have hRmeas (i : I) : Measurable (R i) :=
    measurable_finiteResidual_node s D.β (oldTime D) ht.le _ (htime i)
  have hR_eq (i : I) (p : Sample D) : R i p = vectorSpinHessianEnergy s D.β (oldTime D)
      ((m+1)+2-vectorPosteriorFeatureTime i) p.2
      (p.1.1, vectorFiniteState s D.β (oldTime D) ht.le (u i : ℝ).toNNReal p.1) :=
    finiteResidual_at_node s D.β (oldTime D) ht.le _ (htime i) p
  have hR (i : I) (p : Sample D) : 0 ≤ R i p := by
    rw [hR_eq]
    exact vectorFieldHessian_quadratic_nonneg s _ _ _ _ _ _
  have hRi (i : I) : Integrable (R i) P := by
    obtain ⟨B, _, hB⟩ := exists_vectorSpinHessianEnergy_bound (n := D.N) s D.β (oldTime D)
      ((m+1)+2-vectorPosteriorFeatureTime i)
    apply bounded_real_integrable (P := P) _ (hRmeas i) B
    intro p
    rw [hR_eq, Real.norm_eq_abs]
    exact hB _ _
  have hYmeas : Measurable (fun q => ∫ p, Y q p ∂P) :=
    ((measurable_dyadicResidual D j).stronglyMeasurable.integral_prod_right' (ν := P)).measurable
  have hYi : Integrable (fun q => d q ^ 2 * ∫ p, Y q p ∂P) μ := by
    apply integrable_density_mul hd₂ hYmeas (4*(D.N : ℝ)^2)
    intro q
    simpa only [probReal_univ, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := P) (.of_forall (dyadicResidual_bound D j q)))
  have he : (∫ q, d q ^ 2 * ∫ p, Y q p ∂P ∂μ) =
      ∑ i, (∫ q in T i, d q ^ 2 ∂μ) * ∫ p, R i p ∂P := by
    rw [grid_cells_integral D.profile.val m hYi]
    apply Finset.sum_congr rfl
    intro i _
    rw [← integral_mul_const]
    exact setIntegral_congr_fun (hT i) fun q hq => by
      simp_rw [hY hq]
  rw [funext hF]
  apply (finite_payoff_variance D.positiveSize s _ _ _ D.positiveBeta.ne' ht
    (Paper.parisiGridSchemeOverlap_one _) hfloor φ L hLip).trans
  change (∫ p, ((∑ i, w i * (L i : ℝ)^2 * R i p) / (D.N : ℝ)^2) ∂P) ≤ _
  rw [integral_div, integral_finsetSum _ (fun i _ => (hRi i).const_mul _), he]
  simp_rw [integral_const_mul]
  calc
    _ ≤ (∑ i, ((ℓ : ℝ)^2 * ∫ q in T i, d q ^ 2 ∂μ) * ∫ p, R i p ∂P) / (D.N : ℝ)^2 :=
      div_le_div_of_nonneg_right
        (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hJ i) (integral_nonneg (hR i)))
        (sq_nonneg _)
    _ = _ := by
      simp_rw [mul_assoc, ← Finset.mul_sum]
      ring

private theorem physicalLaw_probability (D : Trial) : IsProbabilityMeasure (physicalLaw D) :=
  vectorMeasureSpinPathLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem finite_spin_integrable {n : ℕ} (Q : Measure (Configuration n)) [IsFiniteMeasure Q]
    (f : Configuration n → ℝ) : Integrable f Q :=
  (integrable_const (∑ σ, ‖f σ‖)).mono' (measurable_of_finite f).aestronglyMeasurable
    (.of_forall fun σ => Finset.single_le_sum (fun τ _ => norm_nonneg (f τ)) (Finset.mem_univ σ))

private theorem residual_average_eq_trace {n : ℕ} (Q : Measure (Configuration n))
    [IsProbabilityMeasure Q] (m : Field n) (H : Field n →L[ℝ] Field n)
    (hm : ∀ i, (∫ σ, Paper.spinSign (σ i) ∂Q) = m i) :
    (∑ σ, residualEnergy m σ H * Q.real {σ}) =
      ∑ i : Fin n, ∑ j : Fin n, (H (EuclideanSpace.single j 1)) i *
        ((∑ σ : Configuration n, Paper.spinSign (σ j) * Paper.spinSign (σ i) * Q.real {σ}) -
          m j * m i) := by
  classical
  let M (i : Fin n) (σ : Configuration n) := Paper.spinSign (σ i)
  have hsum : ∑ σ : Configuration n, Q.real {σ} = 1 := by
    have h := integral_fintype (finite_spin_integrable Q (fun _ => 1))
    simpa only [integral_const, smul_eq_mul, mul_one, probReal_univ] using h.symm
  have hfirst (i : Fin n) : (∑ σ, M i σ * Q.real {σ}) = m i := by
    rw [← hm i, integral_fintype (finite_spin_integrable Q (M i))]
    simp only [M, smul_eq_mul, mul_comm]
  have hres (i j : Fin n) :
      (∑ σ, (M i σ - m i) * (M j σ - m j) * Q.real {σ}) =
        (∑ σ, M j σ * M i σ * Q.real {σ}) - m j * m i := by
    calc
      _ = (∑ σ, M j σ * M i σ * Q.real {σ}) - m i * (∑ σ, M j σ * Q.real {σ}) -
          m j * (∑ σ, M i σ * Q.real {σ}) + (m i * m j) * (∑ σ, Q.real {σ}) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro σ _
        ring
      _ = _ := by rw [hfirst i, hfirst j, hsum]; ring
  simp only [residualEnergy, euclidean_clm_quadratic_eq_sum, PiLp.sub_apply, spinVector, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  change (∑ σ, (H (EuclideanSpace.single j 1)) i * (M i σ - m i) * (M j σ - m j) * Q.real {σ}) = _
  calc
    _ = (H (EuclideanSpace.single j 1)) i * (∑ σ, (M i σ - m i) * (M j σ - m j) * Q.real {σ}) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun σ _ => by ring
    _ = _ := by rw [hres i j]

private theorem physicalResidual_trace (D : Trial) (ht : oldTime D < 1) (q : Level) :
    (∫ z, physicalResidual D q z ∂physicalLaw D) = plantedPinTrace D q := by
  classical
  let P := physicalLaw D
  let μ := D.profile.val
  let β := D.β
  let t := oldTime D
  let θ := oldTimeBound D
  let ambient : MeasurableSpace (Sample D) := inferInstance
  let m := vectorSpinPast D.N (q : ℝ).toNNReal
  let _ : MeasurableSpace (Sample D) := ambient
  let Q (z : Sample D) := cavityVectorEndpointSpinKernel μ β t θ q
    (z.1.1, vectorMeasureState μ β t θ (q : ℝ).toNNReal z.1)
  let X (σ : Configuration D.N) (z : Sample D) :=
    ({σ} : Set (Configuration D.N)).indicator (fun _ => (1 : ℝ)) z.2
  let F (σ : Configuration D.N) (z : Sample D) := physicalResidual D q (z.1,σ)
  have : IsProbabilityMeasure P := physicalLaw_probability D
  have hX (σ : Configuration D.N) : Measurable (X σ) :=
    (measurable_of_finite (({σ} : Set (Configuration D.N)).indicator (fun _ => (1:ℝ)))).comp measurable_snd
  have hXB (σ : Configuration D.N) (z : Sample D) : ‖X σ z‖ ≤ 1 := by
    by_cases hh : z.2 = σ <;> simp [X, hh]
  have hF (σ : Configuration D.N) : StronglyMeasurable[m] (F σ) := by
    let _ : MeasurableSpace (Sample D) := m
    have hfst : @Measurable (Sample D) (VectorDisorderBrownianSample D.N)
        m (vectorBrownianFiltration D.N (q : ℝ).toNNReal) Prod.fst :=
      comap_measurable Prod.fst
    have hM := (adapted_vectorMeasureSpinMean (n := D.N) μ β t θ q).comp hfst
    have hH := (adapted_vectorMeasureHessianProcess (n := D.N) μ β t θ q).comp hfst
    have hmR := measurable_residualEnergy (H := fun z : Sample D =>
        vectorMeasureHessianProcess μ β t θ q z.1) hM (measurable_const (a := σ))
      (fun i j => by
        have hc : Continuous (fun H : Field D.N →L[ℝ] Field D.N => (H (EuclideanSpace.single j 1)) i) :=
          (EuclideanSpace.proj i).continuous.comp (continuous_id.clm_apply continuous_const)
        exact hc.measurable.comp hH)
    exact hmR.stronglyMeasurable
  have hFsum : (fun z => ∑ σ, F σ z * X σ z) = physicalResidual D q := by
    funext z
    rw [Finset.sum_eq_single z.2]
    · simp [F, X, Prod.mk.eta]
    · intro σ _ hσ
      simp [X, Ne.symm hσ]
    · simp
  have hCond := condExp_bounded_random_linear (P := P) m (vectorSpinPast_le D.N _)
    F X hF hX (4 * (D.N : ℝ)^2) (by positivity)
    (fun σ z => physicalResidual_bound D q (z.1,σ)) hXB
  rw [hFsum] at hCond
  have hker := vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N) μ β t D.s θ q
  have hKernel (d : Configuration D.N → ℝ) :
      P[(fun z => d z.2) | m] =ᵐ[P] fun z => ∫ σ, d σ ∂Q z := by
    apply (vectorConditionalTerminalSpinKernel_condExp μ β t D.s θ q d).trans
    filter_upwards [hker] with z hz
    rw [hz]
  have hCondX (σ : Configuration D.N) :
      P[X σ | m] =ᵐ[P] fun z => (Q z).real {σ} := by
    filter_upwards [hKernel (({σ} : Set (Configuration D.N)).indicator (fun _ => (1 : ℝ)))] with z hz
    simpa only [X, integral_indicator_const _ (measurableSet_singleton σ), smul_eq_mul, mul_one] using hz
  have hMean (i : Fin D.N) : (fun z => ∫ σ, Paper.spinSign (σ i) ∂Q z) =ᵐ[P]
      fun z => spinMean D q z.1 i :=
    (hKernel _).symm.trans (vectorMeasureSpinPathLaw_spin_condExp μ β t D.s D.positiveBeta.ne' ht q i)
  rw [← integral_condExp (μ := P) (m := m) (f := physicalResidual D q) (vectorSpinPast_le D.N _)]
  apply integral_congr_ae
  filter_upwards [hCond, ae_all_iff.mpr hCondX, ae_all_iff.mpr hMean] with z hz hzx hzm
  have : IsProbabilityMeasure (Q z) := by dsimp [Q]; infer_instance
  rw [hz]
  simp_rw [hzx]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  exact residual_average_eq_trace (Q z) (spinMean D q z.1)
    (vectorMeasureHessianProcess μ β t θ q z.1) hzm

private theorem unary_payoff_variance (D : Trial) (ht : oldTime D < 1)
    (Λ : SignedMeasure Level) (a : ℝ≥0) (Ψ : Level × (ℝ × ℝ) → ℝ)
    (hΨ : Measurable Ψ) (hLip : AnchoredPinTest Λ.totalVariation a Ψ)
    (hzero : ∀ q, Ψ (q, (0, 0)) = 0) (hac : Λ.totalVariation ≪ freeMeasure D)
    (hd₂ : MemLp (fun q => (Λ.totalVariation.rnDeriv (freeMeasure D) q).toReal) 2 (freeMeasure D)) :
    variance (unaryPlantedPayoff D Λ Ψ) (physicalLaw D) ≤
      unaryPlantedTracePrice D a (fun q => (Λ.totalVariation.rnDeriv (freeMeasure D) q).toReal) ∧
    Measurable (unaryPlantedPayoff D Λ Ψ) ∧
    ∃ B : ℝ, ∀ z, ‖unaryPlantedPayoff D Λ Ψ z‖ ≤ B := by
  let μ := freeMeasure D
  have : IsFiniteMeasure μ := parisiFreeMeasure_finite D.profile.val D.s
  let d := fun q => (Λ.totalVariation.rnDeriv μ q).toReal
  let κ := Λ.rnDeriv μ
  let ℓ := 2 * a
  let A := fun v : Level × ℝ => Ψ (v.1, (2 * v.2 - expectedSelfOverlap D v.1, 0))
  let score := spinScore D
  let Sj (j : ℕ) (q : Level) : Sample D → ℝ :=
    vectorDyadicOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D) q j
  let Pj j := vectorFiniteSpinPathLaw (n := D.N)
    (Paper.parisiGridRSBScheme D.profile.val (vectorDyadicIndex j))
    D.β (oldTime D) D.s (oldTimeBound D)
  let F (S : Level → Sample D → ℝ) (z : Sample D) := ∫ q, κ q * A (q,S q z) ∂μ
  let B : ℝ := (∫ q, ‖κ q‖ ∂μ) * ((a : ℝ) * 4)
  have hκ : Measurable κ := Λ.measurable_rnDeriv μ
  have hκi : Integrable κ μ := Λ.integrable_rnDeriv μ
  have hd : Integrable d μ := MemLp.integrable (by norm_num) hd₂
  have hd0 (q : Level) : 0 ≤ d q := ENNReal.toReal_nonneg
  have hE : Measurable (expectedSelfOverlap D) :=
    (continuous_vectorMeanOverlap (n := D.N) D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).measurable
  have hA : Measurable A := hΨ.comp (measurable_fst.prodMk
    (((measurable_snd.const_mul 2).sub (hE.comp measurable_fst)).prodMk measurable_const))
  have hAs (q : Level) : LipschitzWith ℓ (fun x => A (q,x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    have h := (hLip.1 q 0).dist_le_mul (2*x - expectedSelfOverlap D q) (2*y - expectedSelfOverlap D q)
    have hEq : (2*x - expectedSelfOverlap D q) - (2*y - expectedSelfOverlap D q) = 2*(x-y) := by ring
    simp only [Real.dist_eq, hEq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    simpa only [A, ℓ, Real.dist_eq, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc, mul_left_comm (2:ℝ)] using h
  have hAp (q : Level) (x : ℝ) : ‖A (q,x)‖ ≤ (a : ℝ) * (2*‖x‖+1) :=
    pinTest_bound_at D hLip hzero q x
  have hA4 (q : Level) (x : ℝ) (hx : ‖x‖ ≤ 3/2) : ‖A (q,x)‖ ≤ (a : ℝ) * 4 :=
    (hAp q x).trans (mul_le_mul_of_nonneg_left (by linarith) a.2)
  have hSB (q : Level) (z : Sample D) : ‖score q z‖ ≤ 3/2 :=
    vectorMeasureOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q z
  have hSjB (j : ℕ) (q : Level) (z : Sample D) : ‖Sj j q z‖ ≤ 3/2 :=
    vectorDyadicOverlapScore_bound D.profile.val D.β (oldTime D) (oldTimeBound D) q j z
  have hSm : Measurable (fun v : Level × Sample D => score v.1 v.2) :=
    measurable_uncurry_vectorMeasureOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D)
  have hSjm (j : ℕ) : Measurable (fun v : Level × Sample D => Sj j v.1 v.2) :=
    measurable_uncurry_vectorDyadicOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D) j
  have hFm (S : Level → Sample D → ℝ)
      (hS : Measurable (fun v : Level × Sample D => S v.1 v.2)) :
      Measurable (F S) := by
    have hm : Measurable (fun v : Level × Sample D => κ v.1 * A (v.1, S v.1 v.2)) :=
      (hκ.comp measurable_fst).mul (hA.comp (measurable_fst.prodMk hS))
    exact (hm.stronglyMeasurable.integral_prod_left' (μ := μ)).measurable
  have hFB (S : Level → Sample D → ℝ)
      (hS : Measurable (fun v : Level × Sample D => S v.1 v.2))
      (hSb : ∀ q z, ‖S q z‖ ≤ 3/2) (z : Sample D) : ‖F S z‖ ≤ B := by
    have hh : Measurable (fun q => A (q,S q z)) :=
      hA.comp (measurable_id.prodMk (Measurable.of_uncurry_right (f := S) (y := z) hS))
    have hi := integrable_density_mul hκi hh _ (fun q => hA4 q _ (hSb q z))
    dsimp only [F, B]
    rw [← integral_mul_const]
    exact (norm_integral_le_integral_norm _).trans
      (integral_mono hi.norm (hκi.norm.mul_const _) fun q => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hA4 q _ (hSb q z)) (norm_nonneg _))
  have hFL (w : VectorDisorderBrownianSample D.N) (σ : Configuration D.N) :
      Tendsto (fun j => F (Sj j) (w,σ)) atTop (𝓝 (F score (w,σ))) := by
    apply tendsto_integral_of_dominated_convergence (fun q => ‖κ q‖ * ((a : ℝ) * 4))
    · intro j
      have hj := Measurable.of_uncurry_right (f := Sj j) (y := (w,σ)) (hSjm j)
      exact (hκ.mul (hA.comp (measurable_id.prodMk hj))).aestronglyMeasurable
    · exact hκi.norm.mul_const _
    · intro j
      exact .of_forall fun q => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (hA4 q _ (hSjB j q (w,σ))) (norm_nonneg _)
    · apply Eventually.of_forall
      intro q
      exact ((hAs q).continuous.tendsto _ |>.comp
        (tendsto_vectorDyadicOverlapScore D.profile.val D.β (oldTime D) (oldTimeBound D) q w σ)).const_mul _
  have hv := tendsto_variance_vectorDyadicSpinPathLaw_bounded D.profile.val D.β (oldTime D) D.s
    (oldTimeBound D) (fun j => F (Sj j)) (F score) B (by dsimp [B]; positivity)
    (fun j => hFm _ (hSjm j)) (hFm _ hSm) (fun j => hFB _ (hSjm j) (hSjB j))
    (hFB _ hSm hSB) hFL
  let C := 4 * (D.N : ℝ)^2
  have hP (j : ℕ) : IsProbabilityMeasure (Pj j) :=
    vectorFiniteSpinPathLaw_probability _ _ _ _ _
  have hInt (q : Level) :
      Tendsto (fun j => ∫ z, dyadicResidual D j q z ∂Pj j) atTop
        (𝓝 (∫ z, physicalResidual D q z ∂physicalLaw D)) :=
    tendsto_integral_vectorDyadicSpinPathLaw_bounded D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
      (fun j => dyadicResidual D j q) (physicalResidual D q) C (by positivity)
      (fun j => Measurable.of_uncurry_left (x := q) (f := dyadicResidual D j) (measurable_dyadicResidual D j))
      (Measurable.of_uncurry_left (x := q) (f := physicalResidual D) (measurable_physicalResidual D))
      (fun j => dyadicResidual_bound D j q) (physicalResidual_bound D q)
      (fun w σ => tendsto_dyadicResidual D q (w,σ))
  have hr :
      Tendsto (fun j => ∫ q, d q ^ 2 * (∫ z, dyadicResidual D j q z ∂Pj j) ∂μ) atTop
        (𝓝 (∫ q, d q ^ 2 * (∫ z, physicalResidual D q z ∂physicalLaw D) ∂μ)) := by
    apply tendsto_integral_of_dominated_convergence (fun q => d q ^ 2 * C)
    · intro j
      have : IsProbabilityMeasure (Pj j) := hP j
      exact hd₂.integrable_sq.aestronglyMeasurable.mul
        (measurable_dyadicResidual D j).stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    · exact hd₂.integrable_sq.mul_const C
    · intro j
      have : IsProbabilityMeasure (Pj j) := hP j
      apply Eventually.of_forall
      intro q
      rw [norm_mul, Real.norm_of_nonneg (sq_nonneg (d q))]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      simpa only [probReal_univ, mul_one] using
        (norm_integral_le_of_norm_le_const (μ := Pj j) (.of_forall (dyadicResidual_bound D j q)))
    · exact .of_forall fun q => (hInt q).const_mul _
  have hvle := le_of_tendsto_of_tendsto hv (hr.const_mul ((ℓ : ℝ)^2 / (D.N : ℝ)^2))
    (.of_forall fun j => dyadic_payoff_bound D ht κ d hκ hd hd₂.integrable_sq hd0
      (norm_signed_density_le Λ μ) A hA ℓ hAs (2*(a : ℝ)) (fun q x => by
        have h := hAp q x
        nlinarith only [h, a.2]) j)
  have hEq : unaryPlantedPayoff D Λ Ψ = F score := by
    funext z
    change signedIntegral Λ (fun q => A (q,score q z)) = ∫ q, κ q * A (q,score q z) ∂μ
    apply signedIntegral_density Λ μ hac _
    have hm : Measurable (fun q => A (q,score q z)) :=
      hA.comp (measurable_id.prodMk (Measurable.of_uncurry_right (f := score) (y := z) hSm))
    exact (integrable_const ((a : ℝ) * 4)).mono' hm.aestronglyMeasurable
      (.of_forall fun q => hA4 q _ (hSB q z))
  rw [hEq]
  refine ⟨?_, hFm _ hSm, B, hFB _ hSm hSB⟩
  unfold unaryPlantedTracePrice
  simp_rw [physicalResidual_trace D ht] at hvle
  have he : ((ℓ : ℝ)^2 / (D.N : ℝ)^2) = 4 * (a : ℝ)^2 / (D.N : ℝ)^2 := by
    push_cast [ℓ]
    ring
  rw [he] at hvle
  exact hvle

private theorem centered_pairing_sq_le_price {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F W : Ω → ℝ} {T : ℝ}
    (hFm : Measurable F) (hWm : Measurable W)
    (B C : ℝ) (hFb : ∀ z, ‖F z‖ ≤ B) (hWb : ∀ z, ‖W z‖ ≤ C)
    (hWzero : (∫ z, W z ∂P) = 0) (hVar : variance F P ≤ T) :
    (∫ z, W z * F z ∂P) ^ 2 ≤ (∫ z, (W z) ^ 2 ∂P) * T := by
  let m := ∫ z, F z ∂P
  let G := fun z => F z - m
  have hWL : MemLp W (ENNReal.ofReal 2) P :=
    MemLp.of_bound hWm.aestronglyMeasurable C (.of_forall hWb)
  have hGL : MemLp G (ENNReal.ofReal 2) P :=
    MemLp.of_bound (hFm.sub measurable_const).aestronglyMeasurable (B + ‖m‖)
      (.of_forall fun z => (norm_sub_le _ _).trans (add_le_add (hFb z) le_rfl))
  have hWI : Integrable W P := MemLp.integrable (by norm_num) hWL
  have hWG : Integrable (fun z => W z * G z) P := by
    apply integrable_density_mul hWI (hFm.sub measurable_const) (B + ‖m‖)
    exact fun z => (norm_sub_le _ _).trans (add_le_add (hFb z) le_rfl)
  have hEq : (∫ z, W z * F z ∂P) = ∫ z, W z * G z ∂P := by
    have he : (fun z => W z * F z) = fun z => W z * G z + W z * m := by
      funext z
      dsimp [G]
      ring
    rw [he, integral_add hWG (hWI.mul_const m), integral_mul_const, hWzero, zero_mul, add_zero]
  let A := ∫ z, (W z)^2 ∂P
  let E := ∫ z, (G z)^2 ∂P
  have hA : 0 ≤ A := integral_nonneg fun z => sq_nonneg (W z)
  have hE : 0 ≤ E := integral_nonneg fun z => sq_nonneg (G z)
  have hh := integral_mul_norm_le_Lp_mul_Lq
    (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩) hWL hGL
  have heq (f : Ω → ℝ) : (∫ z, ‖f z‖ ^ (2:ℝ) ∂P) = ∫ z, (f z)^2 ∂P := by
    apply integral_congr_ae
    exact .of_forall fun z => by simp [Real.norm_eq_abs, sq_abs]
  rw [heq W, heq G, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hh
  have hAbs : |∫ z, W z * G z ∂P| ≤ √A * √E := by
    refine abs_integral_le_integral_abs.trans ?_
    simpa only [abs_mul, ← Real.norm_eq_abs] using hh
  rw [variance_eq_integral hFm.aemeasurable] at hVar
  calc
    _ = |∫ z, W z * G z ∂P|^2 := by rw [hEq, sq_abs]
    _ ≤ (√A * √E)^2 := pow_le_pow_left₀ (abs_nonneg _) hAbs 2
    _ = A * E := by rw [mul_pow, Real.sq_sqrt hA, Real.sq_sqrt hE]
    _ ≤ _ := mul_le_mul_of_nonneg_left hVar hA

end SKUpper

public theorem SKUpper.W.K_II_10_1_centeredPairingV2_733345f666e5.main :
    SKUpper.MarkedLimitStatement → SKUpper.UnaryPlantedCenteredPairingV2Statement := by
  intro _ D _ hρ Λ a Ψ hΨ hLip hzero hac d hd W hW ⟨C,hC⟩ hWzero
  have ht : SKUpper.oldTime D < 1 := by unfold SKUpper.oldTime; linarith
  have : IsProbabilityMeasure (SKUpper.physicalLaw D) := SKUpper.physicalLaw_probability D
  obtain ⟨hv, hm, B, hb⟩ := SKUpper.unary_payoff_variance D ht Λ a Ψ hΨ hLip hzero hac hd
  exact SKUpper.centered_pairing_sq_le_price hm hW B C hb hC hWzero hv
