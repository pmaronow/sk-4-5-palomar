module
public import SKUpper.Statements.I.AffineVarianceConcavityParts
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Probability.Distributions.Gaussian.Fernique

noncomputable section

open Set Filter Function MeasureTheory ProbabilityTheory QuantitativeFollowup
open scoped BigOperators ContDiff ENNReal NNReal Topology

namespace SKUpper
open GaussianVarianceGrid

section Regularity

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def BoundedDerivatives (f : E → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ n : ℕ, n ≠ 0 → ∃ C ≥ (0 : ℝ), ∀ x, ‖iteratedFDeriv ℝ n f x‖ ≤ C

private theorem clm_derivative_bound (L : E →L[ℝ] F) (n : ℕ) (hn : n ≠ 0) (x : E) :
    ‖iteratedFDeriv ℝ n L x‖ ≤ ‖L‖ := by
  cases n with
  | zero => contradiction
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv]
    have h : fderiv ℝ (⇑L) = fun _ => L := funext fun _ => L.fderiv
    rw [h]
    cases n <;> simp [iteratedFDeriv_succ_const]

private theorem boundedDerivatives_clm (L : E →L[ℝ] ℝ) : BoundedDerivatives L :=
  ⟨L.contDiff, fun n hn => ⟨‖L‖, norm_nonneg _, clm_derivative_bound L n hn⟩⟩

private theorem boundedDerivatives_const (c : ℝ) : BoundedDerivatives (fun _ : E => c) :=
  ⟨contDiff_const, fun n hn => ⟨0, le_rfl, fun x => by
    simp [iteratedFDeriv_const_of_ne hn]⟩⟩

private theorem BoundedDerivatives.add {f g : E → ℝ}
    (hf : BoundedDerivatives f) (hg : BoundedDerivatives g) :
    BoundedDerivatives (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun n hn => ?_⟩
  obtain ⟨A, hA, h₁⟩ := hf.2 n hn
  obtain ⟨B, hB, h₂⟩ := hg.2 n hn
  refine ⟨A + B, add_nonneg hA hB, fun x => ?_⟩
  change ‖iteratedFDeriv ℝ n (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add (hf.1.of_le (by simp)) (hg.1.of_le (by simp))]
  exact (norm_add_le _ _).trans (add_le_add (h₁ x) (h₂ x))

private theorem BoundedDerivatives.const_mul {f : E → ℝ} (hf : BoundedDerivatives f)
    (c : ℝ) : BoundedDerivatives (fun x => c * f x) := by
  refine ⟨contDiff_const.mul hf.1, fun n hn => ?_⟩
  obtain ⟨C, hC, hb⟩ := hf.2 n hn
  refine ⟨‖c‖ * C, mul_nonneg (norm_nonneg _) hC, fun x => ?_⟩
  simp only [← smul_eq_mul, iteratedFDeriv_const_smul_apply' (hf.1.contDiffAt.of_le (by simp)),
    norm_smul]
  gcongr
  exact hb x

private theorem BoundedDerivatives.sub {f g : E → ℝ}
    (hf : BoundedDerivatives f) (hg : BoundedDerivatives g) :
    BoundedDerivatives (fun x => f x - g x) := by
  simpa [sub_eq_add_neg] using hf.add (hg.const_mul (-1))

private theorem boundedDerivatives_sum {α : Type*} (s : Finset α) (f : α → E → ℝ)
    (h : ∀ j ∈ s, BoundedDerivatives (f j)) :
    BoundedDerivatives (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (boundedDerivatives_const (E := E) 0)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private theorem iterated_affine {g : F → ℝ} (hg : ContDiff ℝ ∞ g) (L : E →L[ℝ] F)
    (b : F) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (fun z => g (L z + b)) x =
      (iteratedFDeriv ℝ n g (L x + b)).compContinuousLinearMap (fun _ => L) := by
  change iteratedFDeriv ℝ n ((fun z => g (z + b)) ∘ L) x = _
  have hs : ContDiff ℝ ∞ (fun z => g (z + b)) :=
    hg.comp (contDiff_id.add contDiff_const)
  rw [L.iteratedFDeriv_comp_right hs x (by simp), iteratedFDeriv_comp_add_right]

private theorem BoundedDerivatives.affine {g : F → ℝ} (hg : BoundedDerivatives g)
    (L : E →L[ℝ] F) (b : F) : BoundedDerivatives (fun z => g (L z + b)) := by
  refine ⟨hg.1.comp (L.contDiff.add contDiff_const), fun n hn => ?_⟩
  obtain ⟨C, hC, hb⟩ := hg.2 n hn
  refine ⟨C * ‖L‖ ^ n, by positivity, fun x => ?_⟩
  rw [iterated_affine hg.1]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (by simpa using mul_le_mul_of_nonneg_right (hb (L x + b)) (pow_nonneg (norm_nonneg L) n))

private theorem BoundedDerivatives.lipschitz {f : E → ℝ} (hf : BoundedDerivatives f) :
    ∃ C : ℝ≥0, LipschitzWith C f := by
  obtain ⟨C, hC, hb⟩ := hf.2 1 (by decide)
  refine ⟨⟨C, hC⟩, lipschitzWith_of_nnnorm_fderiv_le (hf.1.differentiable (by simp)) ?_⟩
  intro x
  exact_mod_cast (by simpa only [norm_iteratedFDeriv_one] using hb x :
    ‖fderiv ℝ f x‖ ≤ C)

private theorem derivative_power_bound {α : Type*} {d : ℕ → α → ℝ}
    (h : ∀ n : ℕ, n ≠ 0 → ∃ C ≥ (0 : ℝ), ∀ a, d n a ≤ C) (n : ℕ) :
    ∃ D ≥ (1 : ℝ), ∀ i : ℕ, i ≠ 0 → i ≤ n → ∀ a, d i a ≤ D ^ i := by
  classical
  have h' (i : ℕ) : ∃ C ≥ (0 : ℝ), i ≠ 0 → ∀ a, d i a ≤ C := by
    by_cases hi : i = 0
    · exact ⟨0, le_rfl, fun hn => (hn hi).elim⟩
    · obtain ⟨C, hC, hb⟩ := h i hi
      exact ⟨C, hC, fun _ => hb⟩
  choose C hC hb using h'
  let D := 1 + ∑ i ∈ Finset.range (n + 1), C i
  have hD : 1 ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hC i)
  refine ⟨D, hD, fun i hi hin a => (hb i hi a).trans ?_⟩
  calc
    C i ≤ ∑ j ∈ Finset.range (n + 1), C j :=
      Finset.single_le_sum (fun j _ => hC j) (Finset.mem_range.mpr (Nat.lt_succ_of_le hin))
    _ ≤ D := by dsimp [D]; linarith
    _ ≤ D ^ i := by
      simpa only [pow_one] using pow_le_pow_right₀ hD (Nat.one_le_iff_ne_zero.mpr hi)

private theorem exp_derivative_bound {α : Type*} {g : E → α → ℝ}
    (hs : ∀ a, ContDiff ℝ ∞ (g · a))
    (hb : ∀ n : ℕ, n ≠ 0 → ∃ C ≥ (0 : ℝ), ∀ x a,
      ‖iteratedFDeriv ℝ n (g · a) x‖ ≤ C) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x a,
      ‖iteratedFDeriv ℝ n (fun z => Real.exp (g z a)) x‖ ≤ C * Real.exp (g x a) := by
  have hb' (i : ℕ) (hi : i ≠ 0) : ∃ C ≥ (0 : ℝ), ∀ p : E × α,
      ‖iteratedFDeriv ℝ i (g · p.2) p.1‖ ≤ C := by
    obtain ⟨C, hC, h⟩ := hb i hi
    exact ⟨C, hC, fun p => h p.1 p.2⟩
  obtain ⟨D, hD, hbound⟩ := derivative_power_bound hb' n
  refine ⟨(n.factorial : ℝ) * D ^ n, by positivity, fun x a => ?_⟩
  have h := norm_iteratedFDeriv_comp_le Real.contDiff_exp (hs a)
    (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω)) x
    (C := Real.exp (g x a)) (D := D)
    (fun i _ => by
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_eq_iterate, Real.iter_deriv_exp,
        Real.norm_of_nonneg (Real.exp_pos _).le])
    (fun i hi hin => hbound i (by omega) hin (x, a))
  change ‖iteratedFDeriv ℝ n (fun z => Real.exp (g z a)) x‖ ≤ _ at h
  simpa only [mul_right_comm] using h

private theorem log_boundedDerivatives {A : E → ℝ} (hA : ContDiff ℝ ∞ A) (hp : ∀ x, 0 < A x)
    (hb : ∀ n : ℕ, n ≠ 0 → ∃ C ≥ (0 : ℝ), ∀ x, ‖iteratedFDeriv ℝ n A x‖ ≤ C * A x) :
    BoundedDerivatives (fun x => Real.log (A x)) := by
  refine ⟨hA.log (fun x => (hp x).ne'), fun n hn => ?_⟩

  let B (z x : E) := (A x)⁻¹ • A z
  have hB (x : E) : B x x = 1 := inv_mul_cancel₀ (hp x).ne'
  have hnorm (i : ℕ) (hi : i ≠ 0) : ∃ C ≥ (0 : ℝ), ∀ x : E,
      ‖iteratedFDeriv ℝ i (B · x) x‖ ≤ C := by
    obtain ⟨C, hC, h⟩ := hb i hi
    refine ⟨C, hC, fun x => ?_⟩
    have he := mul_le_mul_of_nonneg_left (h x) (inv_nonneg.mpr (hp x).le)
    rw [mul_left_comm, inv_mul_cancel₀ (hp x).ne', mul_one] at he
    change ‖iteratedFDeriv ℝ i ((A x)⁻¹ • A) x‖ ≤ C
    rw [iteratedFDeriv_const_smul_apply (hA.contDiffAt.of_le (by simp)), norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hp x).le)]
    exact he
  obtain ⟨D, hD, hbound⟩ := derivative_power_bound hnorm n
  let R := ∑ i ∈ Finset.range (n + 1), ‖iteratedFDerivWithin ℝ i Real.log (Ioi 0) 1‖
  have hR : 0 ≤ R := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨(n.factorial : ℝ) * R * D ^ n, by positivity, fun x => ?_⟩
  have hBs : ContDiff ℝ ∞ (B · x) := hA.const_smul _
  have hBp (y : E) : 0 < B y x := mul_pos (inv_pos.mpr (hp x)) (hp y)
  have heq : Real.log ∘ (B · x) = fun y => Real.log (A y) - Real.log (A x) := by
    funext y
    simp only [Function.comp_apply, B, smul_eq_mul, Real.log_mul (inv_ne_zero (hp x).ne')
      (hp y).ne', Real.log_inv]
    ring
  have h := norm_iteratedFDeriv_comp_le' (t := Ioi (0 : ℝ))
    (range_subset_iff.mpr hBp) (uniqueDiffOn_Ioi _)
    (Real.contDiffOn_log.mono (by intro y hy; exact (show 0 < y from hy).ne'))
    hBs (by simp : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω)) x (C := R) (D := D)
    (fun i hi => by
      rw [hB x]
      exact Finset.single_le_sum
        (f := fun j => ‖iteratedFDerivWithin ℝ j Real.log (Ioi 0) 1‖)
        (fun j _ => norm_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)))
    (fun i hi hin => hbound i (by omega) hin x)
  rw [heq] at h
  change ‖iteratedFDeriv ℝ n ((fun y => Real.log (A y)) - (fun _ => Real.log (A x))) x‖ ≤ _ at h
  rw [iteratedFDeriv_sub ((hA.log fun y => (hp y).ne').of_le (by simp))
    contDiff_const, iteratedFDeriv_const_of_ne hn, sub_zero] at h
  exact h

set_option backward.isDefEq.respectTransparency false in

private theorem log_integral_boundedDerivatives {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [NeZero μ] {g : E → α → ℝ}
    (hs : ∀ a, ContDiff ℝ ∞ (g · a))
    (hb : ∀ n : ℕ, n ≠ 0 → ∃ C ≥ (0 : ℝ), ∀ x a,
      ‖iteratedFDeriv ℝ n (g · a) x‖ ≤ C)
    (hi : ∀ x, Integrable (fun a => Real.exp (g x a)) μ)
    (hm : ∀ n x, AEStronglyMeasurable
      (fun a => iteratedFDeriv ℝ n (fun z => Real.exp (g z a)) x) μ) :
    BoundedDerivatives (fun x => Real.log (∫ a, Real.exp (g x a) ∂μ)) := by
  let A (x : E) := ∫ a, Real.exp (g x a) ∂μ
  let Df (n : ℕ) (x : E) (a : α) := iteratedFDeriv ℝ n (fun z => Real.exp (g z a)) x
  let T (x : E) (n : ℕ) := ∫ a, Df n x a ∂μ
  choose C hC hbound using fun n => exp_derivative_bound hs hb n
  have hDi (n : ℕ) (x : E) : Integrable (Df n x) μ :=
    ((hi x).const_mul (C n)).mono' (hm n x) (ae_of_all _ (hbound n x))
  obtain ⟨M, hM, hfirst⟩ := hb 1 (by decide)
  have hlip (a : α) : LipschitzWith ⟨M, hM⟩ (g · a) :=
    lipschitzWith_of_nnnorm_fderiv_le ((hs a).differentiable (by simp)) fun x => by
      exact_mod_cast (by simpa only [norm_iteratedFDeriv_one] using hfirst x a :
        ‖fderiv ℝ (g · a) x‖ ≤ M)
  have hT (n : ℕ) (x : E) :
      HasFDerivAt (fun z => T z n) (T x (n + 1)).curryLeft x := by
    let L : (E [×(n + 1)]→L[ℝ] ℝ) →L[ℝ] E →L[ℝ] (E [×n]→L[ℝ] ℝ) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ).toContinuousLinearEquiv
        |>.toContinuousLinearMap
    change HasFDerivAt (fun z => ∫ a, Df n z a ∂μ) (L (∫ a, Df (n + 1) x a ∂μ)) x
    have hLint : (∫ a, L (Df (n + 1) x a) ∂μ) = L (∫ a, Df (n + 1) x a ∂μ) :=
      ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ)
        (Fₗ := E →L[ℝ] (E [×n]→L[ℝ] ℝ)) L (hDi (n + 1) x)
    rw [← hLint]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
      (F' := fun z a => L (Df (n + 1) z a)) (Metric.ball_mem_nhds x zero_lt_one)
      (Eventually.of_forall (hm n)) (hDi n x)
      (L.continuous.comp_aestronglyMeasurable (hm (n + 1) x))
      (bound := fun a => (C (n + 1) * Real.exp M) * Real.exp (g x a))
      (ae_of_all _ fun a z hz => ?_) ((hi x).const_mul _) (ae_of_all _ fun a z _ => ?_)
    · have hgza : g z a ≤ g x a + M := by
        have hdist := (hlip a).dist_le_mul z x
        rw [Real.dist_eq] at hdist
        have hball : dist z x ≤ 1 := (Metric.mem_ball.mp hz).le
        have hh := (le_abs_self _).trans
          (hdist.trans (mul_le_of_le_one_right hM hball))
        change g z a - g x a ≤ M at hh
        linarith
      change ‖(continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (n + 1) => E) ℝ)
        (Df (n + 1) z a)‖ ≤ _
      rw [LinearIsometryEquiv.norm_map]
      calc
        _ ≤ C (n + 1) * Real.exp (g z a) := hbound (n + 1) z a
        _ ≤ C (n + 1) * Real.exp (g x a + M) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hgza) (hC (n + 1))
        _ = _ := by rw [Real.exp_add]; ring
    · have hsm : ContDiff ℝ ∞ (fun z => Real.exp (g z a)) :=
        Real.contDiff_exp.comp (hs a)
      exact hsm.ftaylorSeries.fderiv n (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n) z
  have hTaylor : HasFTaylorSeriesUpTo ∞ A T := by
    refine ⟨fun x => ?_, fun n _ => hT n, fun n _ => continuous_iff_continuousAt.mpr
      (fun x => (hT n x).continuousAt)⟩
    change (∫ a, Df 0 x a ∂μ).curry0 = A x
    simp only [ContinuousMultilinearMap.curry0_apply,
      ContinuousMultilinearMap.integral_apply (hDi 0 x), Df, iteratedFDeriv_zero_apply, A]
  refine log_boundedDerivatives ⟨T, hTaylor⟩ (fun x => integral_exp_pos (hi x))
    (fun n _ => ⟨C n, hC n, fun x => ?_⟩)
  rw [← hTaylor.eq_iteratedFDeriv (by simp)]
  calc
    ‖T x n‖ ≤ ∫ a, ‖Df n x a‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ a, C n * Real.exp (g x a) ∂μ :=
      integral_mono (hDi n x).norm ((hi x).const_mul _) (hbound n x)
    _ = C n * A x := integral_const_mul ..

private theorem convex_log_integral {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [NeZero μ] {g : E → α → ℝ}
    (hg : ∀ a, ConvexOn ℝ univ (g · a))
    (hi : ∀ x, Integrable (fun a => Real.exp (g x a)) μ) :
    ConvexOn ℝ univ (fun x => Real.log (∫ a, Real.exp (g x a) ∂μ)) := by
  let I (x : E) := ∫ a, Real.exp (g x a) ∂μ
  have hp (x : E) : 0 < I x := integral_exp_pos (hi x)
  have he (x : E) (c : ℝ) :
      (fun a => Real.exp (g x a - c)) = fun a => Real.exp (-c) * Real.exp (g x a) := by
    funext a
    rw [sub_eq_neg_add, Real.exp_add]
  have hint (x : E) (c : ℝ) : Integrable (fun a => Real.exp (g x a - c)) μ := by
    rw [he]
    exact (hi x).const_mul _
  have hInt (x : E) (c : ℝ) :
      (∫ a, Real.exp (g x a - c) ∂μ) = Real.exp (-c) * I x := by
    rw [he, integral_const_mul]
  refine ⟨convex_univ, ?_⟩
  intro x hx y hy a b ha hb hab
  let z := a • x + b • y
  let c := a * Real.log (I x) + b * Real.log (I y)
  change Real.log (I z) ≤ c
  apply (Real.log_le_iff_le_exp (hp z)).2
  have hpoint (u : α) :
      Real.exp (g z u - c) ≤
        a * Real.exp (g x u - Real.log (I x)) + b * Real.exp (g y u - Real.log (I y)) := by
    refine (Real.exp_le_exp.mpr ?_).trans (convexOn_exp.2
      (mem_univ (g x u - Real.log (I x))) (mem_univ (g y u - Real.log (I y))) ha hb hab)
    have h := (hg u).2 hx hy ha hb hab
    change g z u ≤ a * g x u + b * g y u at h
    simp only [smul_eq_mul, c]
    linarith
  have h := integral_mono (hint z c)
    (((hint x (Real.log (I x))).const_mul a).add ((hint y (Real.log (I y))).const_mul b)) hpoint
  change (∫ u, Real.exp (g z u - c) ∂μ) ≤
    ∫ u, a * Real.exp (g x u - Real.log (I x)) + b * Real.exp (g y u - Real.log (I y)) ∂μ at h
  rw [integral_add ((hint x (Real.log (I x))).const_mul a)
    ((hint y (Real.log (I y))).const_mul b)] at h
  simp only [integral_const_mul, hInt, Real.exp_neg, Real.exp_log (hp _),
    inv_mul_cancel₀ (hp _).ne', mul_one, hab] at h
  simpa only [← mul_assoc, mul_inv_cancel₀ (Real.exp_pos c).ne', one_mul, mul_one]
    using mul_le_mul_of_nonneg_left h (Real.exp_pos c).le

end Regularity

section GaussianAverage

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integrable_stdGaussian_exp_norm (c d : ℝ) :
    Integrable (fun x : E => Real.exp (d + c * ‖x‖)) (stdGaussian E) := by
  have := FiniteDimensional.complete ℝ E
  obtain ⟨q, hq, hi⟩ := IsGaussian.exists_integrable_exp_sq (stdGaussian E)
  refine (hi.const_mul (Real.exp (d + (c ^ 2 / 4) / q))).mono' (by fun_prop)
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
  have hc : c * ‖x‖ - q * ‖x‖ ^ 2 ≤ (c ^ 2 / 4) / q :=
    (le_div_iff₀ hq).mpr (by nlinarith [sq_nonneg (q * ‖x‖ - c / 2)])
  linarith

private theorem convex_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : F → ℝ} (hg : ConvexOn ℝ univ g) (L : E →L[ℝ] F) (b : F) :
    ConvexOn ℝ univ (fun z => g (L z + b)) := by
  let A : E →ᵃ[ℝ] F := L.toLinearMap.toAffineMap + AffineMap.const ℝ E b
  have h : ConvexOn ℝ (A ⁻¹' univ) (g ∘ A) := hg.comp_affineMap A
  rw [Set.preimage_univ] at h
  exact h

private theorem gaussian_log_average {r : E → ℝ} (hr : BoundedDerivatives r)
    (hc : ConvexOn ℝ univ r) (L M : E →L[ℝ] E) :
    BoundedDerivatives (fun x => Real.log (∫ y, Real.exp (r (L x + M y)) ∂stdGaussian E)) ∧
      ConvexOn ℝ univ (fun x => Real.log (∫ y, Real.exp (r (L x + M y)) ∂stdGaussian E)) := by
  let g (x y : E) := r (L x + M y)
  have hcont : Continuous r := hr.1.continuous
  obtain ⟨c, hlip⟩ := hr.lipschitz
  have hi (x : E) : Integrable (fun y => Real.exp (g x y)) (stdGaussian E) := by
    refine (integrable_stdGaussian_exp_norm (c * ‖M‖) (r (L x))).mono'
      (by dsimp [g]; fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    have hd := hlip.dist_le_mul (L x + M y) (L x)
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left] at hd
    have hgrowth := (le_abs_self _).trans (hd.trans
      (mul_le_mul_of_nonneg_left (M.le_opNorm y) c.coe_nonneg))
    dsimp [g]
    linarith
  refine ⟨log_integral_boundedDerivatives (stdGaussian E) (fun y => (hr.affine L (M y)).1)
    (fun n hn => ?_) hi (fun n x => ?_),
    convex_log_integral (stdGaussian E) (fun y => convex_affine hc L (M y)) hi⟩
  · obtain ⟨C, hC, hb⟩ := hr.2 n hn
    refine ⟨C * ‖L‖ ^ n, by positivity, fun x y => ?_⟩
    change ‖iteratedFDeriv ℝ n (fun z => r (L z + M y)) x‖ ≤ _
    rw [iterated_affine hr.1]
    exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      (by simpa using mul_le_mul_of_nonneg_right (hb (L x + M y)) (pow_nonneg (norm_nonneg L) n))
  · let F₀ (z : E) := Real.exp (r z)
    have hs : ContDiff ℝ ∞ F₀ := Real.contDiff_exp.comp hr.1
    have hcontD := hs.continuous_iteratedFDeriv (m := n) (by simp)
    change AEStronglyMeasurable (fun y => iteratedFDeriv ℝ n
      (fun z => F₀ (L z + M y)) x) _
    simp_rw [iterated_affine hs]
    exact (ContinuousLinearMap.continuous (ContinuousMultilinearMap.compContinuousLinearMapL
      (fun _ : Fin n => L))).comp_aestronglyMeasurable
      ((hcontD.comp (continuous_const.add M.continuous)).aestronglyMeasurable)

end GaussianAverage

section Grid

variable {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ)

private theorem grid_mass_pos (j : ℕ) : 0 < G.mass j :=
  G.oldMass.1.trans_le (G.monotoneMass (Nat.zero_le j))

private theorem grid_weight_nonneg (i : Fin (K + 2)) : 0 ≤ G.weight i := by
  unfold GaussianVarianceGrid.weight GaussianVarianceGrid.previousMass
  split_ifs with hi
  · rw [hi, sub_zero]
    exact G.oldMass.1.le
  · exact sub_nonneg.mpr (G.monotoneMass (Nat.sub_le _ _))

private def coordinateCLM {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → κ) (c : ι → ℝ) : EuclideanSpace ℝ κ →L[ℝ] EuclideanSpace ℝ ι :=
  (show EuclideanSpace ℝ κ →ₗ[ℝ] EuclideanSpace ℝ ι from
    { toFun := fun z => WithLp.toLp 2 (fun k => c k * z (e k))
      map_add' := fun x y => (WithLp.ext_iff 2).mpr
        (funext fun k => mul_add (c k) (x (e k)) (y (e k)))
      map_smul' := fun a x => (WithLp.ext_iff 2).mpr (funext fun k => by
        change c k * (a * x (e k)) = a * (c k * x (e k))
        ring) }).toContinuousLinearMap

@[simp] private theorem coordinateCLM_apply {ι κ : Type*} [Fintype ι] [Fintype κ]
    (e : ι → κ) (c : ι → ℝ) (z : EuclideanSpace ℝ κ) (k : ι) :
    coordinateCLM e c z k = c k * z (e k) := rfl

private def keepBlockComplementCLM (j : ℕ) : Drivers J →L[ℝ] Drivers J :=
  coordinateCLM id (fun k => if (G.block k).val = j then 0 else 1)

private def keepBlockCLM (j : ℕ) : Drivers J →L[ℝ] Drivers J :=
  coordinateCLM id (fun k => if (G.block k).val = j then 1 else 0)

private theorem replaceBlock_eq (j : ℕ) (z y : Drivers J) :
    G.replaceBlock j z y = keepBlockComplementCLM G j z + keepBlockCLM G j y := by
  apply (WithLp.ext_iff 2).mpr
  funext k
  change (if (G.block k).val = j then y k else z k) =
    keepBlockComplementCLM G j z k + keepBlockCLM G j y k
  by_cases h : (G.block k).val = j <;> simp [keepBlockComplementCLM, keepBlockCLM, h]

private def firstPathCLM : PairDrivers J →L[ℝ] Drivers J :=
  coordinateCLM Sum.inl (fun _ => 1)

private def secondPathCLM (i : Fin (K + 2)) : PairDrivers J →L[ℝ] Drivers J :=
  coordinateCLM (fun k => if (G.block k).val < i.val then Sum.inl k else Sum.inr k) (fun _ => 1)

@[simp] private theorem firstPathCLM_eq (z : PairDrivers J) :
    firstPathCLM z = firstPath z := by
  apply (WithLp.ext_iff 2).mpr
  funext k
  change firstPathCLM z k = z (Sum.inl k)
  simp [firstPathCLM]

@[simp] private theorem secondPathCLM_eq (i : Fin (K + 2)) (z : PairDrivers J) :
    secondPathCLM G i z = G.secondPath i z := by
  apply (WithLp.ext_iff 2).mpr
  funext k
  change secondPathCLM G i z k =
    (if (G.block k).val < i.val then z (Sum.inl k) else z (Sum.inr k))
  by_cases h : (G.block k).val < i.val <;> simp [secondPathCLM, h]

private def spinLinearForm (c : Fin J → ℝ) (σ : QuantitativePaper.Configuration N) :
    Drivers J →L[ℝ] ℝ :=
  ∑ k, (c k * (G.character k).eval σ) • EuclideanSpace.proj k

private theorem spinLinearForm_apply (c : Fin J → ℝ) (σ : QuantitativePaper.Configuration N)
    (z : Drivers J) :
    spinLinearForm G c σ z = ∑ k, c k * z k * (G.character k).eval σ := by
  simp only [spinLinearForm, sum_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

private def energyCLM (σ : QuantitativePaper.Configuration N) : Drivers J →L[ℝ] ℝ :=
  spinLinearForm G (fun k => Real.sqrt (G.varianceAt θ k)) σ

@[simp] private theorem energyCLM_eq (σ : QuantitativePaper.Configuration N) (z : Drivers J) :
    energyCLM G θ σ z = G.energy θ z σ :=
  spinLinearForm_apply G _ σ z

private def contrastCLM (i : Fin (K + 2)) (σ τ : QuantitativePaper.Configuration N) :
    PairDrivers J →L[ℝ] ℝ :=
  (spinLinearForm G (G.energyCoefficient θ) σ).comp firstPathCLM -
    (spinLinearForm G (G.energyCoefficient θ) τ).comp (secondPathCLM G i)

@[simp] private theorem contrastCLM_eq (i : Fin (K + 2))
    (σ τ : QuantitativePaper.Configuration N) (z : PairDrivers J) :
    contrastCLM G θ i σ τ z = G.contrast θ i σ τ z := by
  simp [contrastCLM, spinLinearForm_apply, GaussianVarianceGrid.energyDerivative,
    GaussianVarianceGrid.contrast]

private theorem reversePotential_regular (n : ℕ) :
    BoundedDerivatives (G.reversePotential θ n) ∧
      ConvexOn ℝ univ (G.reversePotential θ n) := by
  induction n with
  | zero =>
    classical
    let μ : Measure (QuantitativePaper.Configuration N) := Measure.count
    let g (z : Drivers J) (σ : QuantitativePaper.Configuration N) := energyCLM G θ σ z
    have hi (z : Drivers J) : Integrable (fun σ => Real.exp (g z σ)) μ := .of_finite
    have ht : (fun z => Real.log (∫ σ, Real.exp (g z σ) ∂μ)) = G.reversePotential θ 0 := by
      funext z
      simp [μ, g, GaussianVarianceGrid.reversePotential]
    rw [← ht]
    refine ⟨log_integral_boundedDerivatives μ (fun σ => (energyCLM G θ σ).contDiff)
      (fun n hn => ?_) hi (fun _ _ => .of_discrete),
      convex_log_integral μ (fun σ => (energyCLM G θ σ).toLinearMap.convexOn convex_univ) hi⟩
    let C := ∑ σ, ‖energyCLM G θ σ‖
    refine ⟨C, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun z σ => ?_⟩
    exact (clm_derivative_bound (energyCLM G θ σ) n hn z).trans
      (Finset.single_le_sum (f := fun τ => ‖energyCLM G θ τ‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ σ))
  | succ n ih =>
    let m := G.mass (K - n)
    have hp : 0 < m := grid_mass_pos G _
    have h := gaussian_log_average (ih.1.const_mul m)
      (show ConvexOn ℝ univ (fun z => m * G.reversePotential θ n z) from ih.2.smul hp.le)
      (keepBlockComplementCLM G (K - n)) (keepBlockCLM G (K - n))
    have h' : (fun z => m⁻¹ * Real.log (∫ y, Real.exp
        (m * G.reversePotential θ n
          (keepBlockComplementCLM G (K - n) z + keepBlockCLM G (K - n) y)) ∂stdGaussian (Drivers J))) =
        G.reversePotential θ (n + 1) := by
      funext z
      simp only [GaussianVarianceGrid.reversePotential, replaceBlock_eq, div_eq_inv_mul, m]
    rw [← h']
    exact ⟨h.1.const_mul _, h.2.smul (inv_nonneg.mpr hp.le)⟩

private theorem convex_sum_univ {E α : Type*} [AddCommGroup E] [Module ℝ E]
    (s : Finset α) (f : α → E → ℝ) (h : ∀ j ∈ s, ConvexOn ℝ univ (f j)) :
    ConvexOn ℝ univ (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (convexOn_const (0 : ℝ) (convex_univ (𝕜 := ℝ) (E := E)))
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (Finset.mem_insert_self ..)).add (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

private theorem pairLogWeight_regular (i : Fin (K + 2))
    (σ τ : QuantitativePaper.Configuration N) :
    BoundedDerivatives (G.pairLogWeight θ i σ τ) ∧
      ConcaveOn ℝ univ (G.pairLogWeight θ i σ τ) := by
  let x := firstPathCLM (J := J)
  let y := secondPathCLM G i
  let H (j : Fin (K + 2)) := G.node θ j
  have hnode (j) : BoundedDerivatives (H j) ∧ ConvexOn ℝ univ (H j) :=
    reversePotential_regular G θ (K + 1 - j.val)
  have hb (j) (L : PairDrivers J →L[ℝ] Drivers J) : BoundedDerivatives (fun z => H j (L z)) := by
    simpa only [add_zero] using (hnode j).1.affine L 0
  have hc (j) (L : PairDrivers J →L[ℝ] Drivers J) : ConvexOn ℝ univ (fun z => H j (L z)) := by
    simpa only [add_zero] using convex_affine (hnode j).2 L 0
  let A := (energyCLM G θ σ).comp x + (energyCLM G θ τ).comp y
  let B (z : PairDrivers J) := ∑ j ∈ Finset.univ.filter (· < i), G.weight j * H j (x z)
  let C (z : PairDrivers J) := (2 * G.mass i.val - G.previousMass i) * H i (x z)
  let D (z : PairDrivers J) := ∑ j ∈ Finset.univ.filter (i < ·),
    G.weight j * (H j (x z) + H j (y z))
  have hEq : G.pairLogWeight θ i σ τ = fun z => A z - B z - C z - D z := by
    funext z
    simp only [GaussianVarianceGrid.pairLogWeight, A, B, C, D, H, x, y, add_apply,
      ContinuousLinearMap.comp_apply, firstPathCLM_eq, secondPathCLM_eq, energyCLM_eq]
  rw [hEq]
  have hFork : 0 ≤ 2 * G.mass i.val - G.previousMass i := by
    have hw := grid_weight_nonneg G i
    have hm := grid_mass_pos G i.val
    unfold GaussianVarianceGrid.weight at hw
    linarith
  have hB : BoundedDerivatives B :=
    boundedDerivatives_sum _ _ (fun j _ => (hb j x).const_mul _)
  have hC : BoundedDerivatives C := (hb i x).const_mul _
  have hD : BoundedDerivatives D :=
    boundedDerivatives_sum _ _ (fun j _ => ((hb j x).add (hb j y)).const_mul _)
  have hB' : ConvexOn ℝ univ B :=
    convex_sum_univ _ _ (fun j _ => (hc j x).smul (grid_weight_nonneg G j))
  have hC' : ConvexOn ℝ univ C := (hc i x).smul hFork
  have hD' : ConvexOn ℝ univ D :=
    convex_sum_univ _ _ (fun j _ => ((hc j x).add (hc j y)).smul (grid_weight_nonneg G j))
  exact ⟨(((boundedDerivatives_clm A).sub hB).sub hC).sub hD,
    (((A.toLinearMap.concaveOn convex_univ).sub hB').sub hC').sub hD'⟩

end Grid

section Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem quadratic_smooth : ContDiff ℝ ∞ (fun x : E => ‖x‖ ^ 2 / 2) :=
  (contDiff_norm_sq ℝ).div_const 2

private theorem quadratic_fderiv :
    fderiv ℝ (fun x : E => ‖x‖ ^ 2 / 2) = innerSL ℝ (E := E) := by
  funext x
  have heq : (fun z : E => ‖z‖ ^ 2 / 2) = fun z => (2 : ℝ)⁻¹ • ‖z‖ ^ 2 := by
    funext z
    simp only [div_eq_inv_mul, smul_eq_mul]
  rw [heq, fderiv_fun_const_smul ((contDiff_norm_sq ℝ (n := (1 : ℕ∞ω))).differentiable (by simp) x),
    fderiv_norm_sq_apply]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

private theorem quadratic_high_derivative (n : ℕ) (x : E) :
    iteratedFDeriv ℝ (n + 3) (fun z : E => ‖z‖ ^ 2 / 2) x = 0 := by
  apply norm_eq_zero.mp
  rw [← norm_iteratedFDeriv_fderiv, quadratic_fderiv, ← norm_iteratedFDeriv_fderiv]
  have h : fderiv ℝ (⇑(innerSL ℝ (E := E))) = fun _ => innerSL ℝ :=
    funext fun _ => (innerSL ℝ).fderiv
  simp [h, iteratedFDeriv_succ_const]

private theorem concave_directionalHessian_nonpos {W : E → ℝ}
    (hW : ContDiff ℝ 2 W) (hc : ConcaveOn ℝ univ W) (x d : E) :
    directionalHessian W x d ≤ 0 := by
  let A : ℝ →ᵃ[ℝ] E :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight d).toLinearMap.toAffineMap + AffineMap.const ℝ ℝ x
  have heq (r : ℝ) : A r = x + r • d := add_comm _ _
  have hc' : ConcaveOn ℝ univ (fun r : ℝ => W (x + r • d)) := by
    have h := hc.comp_affineMap A
    rw [Set.preimage_univ] at h
    simpa only [Function.comp_def, heq] using h
  have hd₁ (r : ℝ) := hasDerivAt_on_affine_line W hW x d r
  have h : Antitone (fun r : ℝ => fderiv ℝ W (x + r • d) d) := by
    rw [← show deriv (fun r : ℝ => W (x + r • d)) = _ from funext fun r => (hd₁ r).deriv]
    exact fun a b hab =>
      hc'.antitoneOn_deriv (fun r _ => (hd₁ r).differentiableAt) (mem_univ a) (mem_univ b) hab
  simpa only [zero_smul, add_zero] using
    (hasDerivAt_directional_on_affine_line W hW x d 0).nonpos_of_antitone h

private theorem posterior_curvature {W : E → ℝ}
    (hW : BoundedDerivatives W) (hc : ConcaveOn ℝ univ W) (c : ℝ) :
    let V := fun z : E => ‖z‖ ^ 2 / 2 - W z + c
    ContDiff ℝ 4 V ∧
      (∀ x d, ‖d‖ ^ 2 ≤ directionalHessian V x d) ∧
      ∃ A B : ℝ, ∀ x, ‖iteratedFDeriv ℝ 3 V x‖ ≤ A ∧ ‖iteratedFDeriv ℝ 4 V x‖ ≤ B := by
  let q (z : E) := ‖z‖ ^ 2 / 2
  let V := (q - W) + (fun _ => c)
  change ContDiff ℝ 4 V ∧ _
  have hq : ContDiff ℝ ∞ q := quadratic_smooth
  have hV : ContDiff ℝ ∞ V := (hq.sub hW.1).add contDiff_const
  refine ⟨hV.of_le (by simp), ?_, ?_⟩
  · intro x d
    have hf₁ : fderiv ℝ V = (⇑(innerSL ℝ (E := E)) - fderiv ℝ W) := by
      funext z
      change fderiv ℝ (fun y => (q - W) y + c) z = _
      rw [fderiv_add_const, fderiv_sub (hq.differentiable (by simp) z)
        (hW.1.differentiable (by simp) z)]
      simp only [quadratic_fderiv, q]
      rfl
    have hd : Differentiable ℝ (fderiv ℝ W) :=
      (hW.1.fderiv_right (m := 1) (by simp)).differentiable (by simp)
    have hn := concave_directionalHessian_nonpos (hW.1.of_le (by simp)) hc x d
    unfold directionalHessian at hn ⊢
    change ‖d‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ V) x d d
    rw [hf₁, fderiv_sub (innerSL ℝ).differentiableAt (hd x), ContinuousLinearMap.fderiv]
    change ‖d‖ ^ 2 ≤ innerSL ℝ d d - fderiv ℝ (fderiv ℝ W) x d d
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
    linarith
  · obtain ⟨A, _, hA⟩ := hW.2 3 (by decide)
    obtain ⟨B, _, hB⟩ := hW.2 4 (by decide)
    refine ⟨A, B, fun x => ?_⟩
    have heq (n : ℕ) : ‖iteratedFDeriv ℝ (n + 3) V x‖ = ‖iteratedFDeriv ℝ (n + 3) W x‖ := by
      have hqW : ContDiff ℝ (↑(n + 3) : ℕ∞ω) (q - W) := (hq.sub hW.1).of_le (by simp)
      rw [show V = (q - W) + (fun _ => c) by rfl,
        iteratedFDeriv_add hqW contDiff_const,
        iteratedFDeriv_const_of_ne (by omega), add_zero,
        iteratedFDeriv_sub (hq.of_le (by simp)) (hW.1.of_le (by simp))]
      simp [q, quadratic_high_derivative]
    exact ⟨(heq 0).trans_le (hA x), (heq 1).trans_le (hB x)⟩

end Curvature

section Symmetry

private def signedPermutation {ι : Type*} [Fintype ι] (e : ι ≃ ι) (c : ι → ℝ)
    (hc : ∀ k, (c k) ^ 2 = 1) : EuclideanSpace ℝ ι ≃ₗᵢ[ℝ] EuclideanSpace ℝ ι where
  toLinearEquiv :=
    { (coordinateCLM e c).toLinearMap with
      invFun := coordinateCLM e.symm (c ∘ e.symm)
      left_inv := fun z => (WithLp.ext_iff 2).mpr (funext fun k => by
        change coordinateCLM e.symm (c ∘ e.symm) (coordinateCLM e c z) k = z k
        simp [← mul_assoc, ← sq, hc])
      right_inv := fun z => (WithLp.ext_iff 2).mpr (funext fun k => by
        change coordinateCLM e c (coordinateCLM e.symm (c ∘ e.symm) z) k = z k
        simp [← mul_assoc, ← sq, hc]) }
  norm_map' := fun z => by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    change ‖coordinateCLM e c z‖ ^ 2 = ‖z‖ ^ 2
    simp only [EuclideanSpace.real_norm_sq_eq, coordinateCLM_apply, mul_pow, hc, one_mul]
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)

@[simp] private theorem signedPermutation_apply {ι : Type*} [Fintype ι] (e : ι ≃ ι)
    (c : ι → ℝ) (hc) (z : EuclideanSpace ℝ ι) (k : ι) :
    signedPermutation e c hc z k = c k * z (e k) := rfl

variable {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ)

private def spinExchange (σ τ : QuantitativePaper.Configuration N) :
    QuantitativePaper.Configuration N ≃ QuantitativePaper.Configuration N :=
  Function.Involutive.toPerm (fun ρ k => if σ k = τ k then ρ k else !(ρ k)) (by
    intro ρ
    funext k
    by_cases h : σ k = τ k <;> simp [h])

@[simp] private theorem spinExchange_left (σ τ : QuantitativePaper.Configuration N) :
    spinExchange σ τ σ = τ := by
  funext k
  change (if σ k = τ k then σ k else !(σ k)) = τ k
  cases σ k <;> cases τ k <;> decide

@[simp] private theorem spinExchange_right (σ τ : QuantitativePaper.Configuration N) :
    spinExchange σ τ τ = σ := by
  have h := (spinExchange σ τ).symm_apply_apply σ
  rw [spinExchange_left] at h
  exact h

private theorem character_eval_sq (χ : GaussianSpinCharacter N)
    (σ : QuantitativePaper.Configuration N) : (χ.eval σ) ^ 2 = 1 := by
  have hs (a : Fin N) : (Paper.spinSign (σ a)) ^ 2 = 1 := by
    cases σ a <;> norm_num [Paper.spinSign]
  cases χ <;> simp [GaussianSpinCharacter.eval, mul_pow, hs]

private theorem character_eval_exchange (χ : GaussianSpinCharacter N)
    (σ τ ρ : QuantitativePaper.Configuration N) :
    χ.eval (spinExchange σ τ ρ) = (χ.eval σ * χ.eval τ) * χ.eval ρ := by
  have hs (k : Fin N) : Paper.spinSign ((spinExchange σ τ ρ) k) =
      (Paper.spinSign (σ k) * Paper.spinSign (τ k)) * Paper.spinSign (ρ k) := by
    change Paper.spinSign (if σ k = τ k then ρ k else !(ρ k)) = _
    cases σ k <;> cases τ k <;> cases ρ k <;> norm_num [Paper.spinSign]
  cases χ <;> simp only [GaussianSpinCharacter.eval, hs] <;> ring

private def gaugeCoefficient (σ τ : QuantitativePaper.Configuration N) (k : Fin J) : ℝ :=
  (G.character k).eval σ * (G.character k).eval τ

private theorem gaugeCoefficient_sq (σ τ : QuantitativePaper.Configuration N) (k : Fin J) :
    (gaugeCoefficient G σ τ k) ^ 2 = 1 := by
  simp [gaugeCoefficient, mul_pow, character_eval_sq]

private def spinGauge (σ τ : QuantitativePaper.Configuration N) : Drivers J ≃ₗᵢ[ℝ] Drivers J :=
  signedPermutation (Equiv.refl _) (gaugeCoefficient G σ τ) (gaugeCoefficient_sq G σ τ)

@[simp] private theorem spinGauge_apply (σ τ : QuantitativePaper.Configuration N)
    (z : Drivers J) (k : Fin J) : spinGauge G σ τ z k = gaugeCoefficient G σ τ k * z k := rfl

private theorem spinLinearForm_gauge (c : Fin J → ℝ) (σ τ ρ : QuantitativePaper.Configuration N)
    (z : Drivers J) :
    spinLinearForm G c ρ (spinGauge G σ τ z) = spinLinearForm G c (spinExchange σ τ ρ) z := by
  simp only [spinLinearForm_apply, spinGauge_apply, character_eval_exchange, gaugeCoefficient]
  exact Finset.sum_congr rfl (fun k _ => by ring)

private theorem energy_gauge (σ τ ρ : QuantitativePaper.Configuration N) (z : Drivers J) :
    G.energy θ (spinGauge G σ τ z) ρ = G.energy θ z (spinExchange σ τ ρ) := by
  simpa only [spinLinearForm_apply, GaussianVarianceGrid.energy] using
    spinLinearForm_gauge G (fun k => Real.sqrt (G.varianceAt θ k)) σ τ ρ z

private theorem replaceBlock_gauge (σ τ : QuantitativePaper.Configuration N) (j : ℕ)
    (z y : Drivers J) :
    G.replaceBlock j (spinGauge G σ τ z) (spinGauge G σ τ y) =
      spinGauge G σ τ (G.replaceBlock j z y) := by
  apply (WithLp.ext_iff 2).mpr
  funext k
  change (if (G.block k).val = j then spinGauge G σ τ y k else spinGauge G σ τ z k) =
    spinGauge G σ τ (G.replaceBlock j z y) k
  simp only [spinGauge_apply, GaussianVarianceGrid.replaceBlock]
  change _ = gaugeCoefficient G σ τ k * (if (G.block k).val = j then y k else z k)
  split_ifs <;> rfl

private theorem reversePotential_gauge (σ τ : QuantitativePaper.Configuration N) (n : ℕ)
    (z : Drivers J) : G.reversePotential θ n (spinGauge G σ τ z) = G.reversePotential θ n z := by
  induction n generalizing z with
  | zero =>
    simp only [GaussianVarianceGrid.reversePotential, energy_gauge]
    exact congrArg Real.log (Fintype.sum_equiv (spinExchange σ τ) _ _ (fun _ => rfl))
  | succ n ih =>
    let T := spinGauge G σ τ
    have hp : MeasurePreserving T (stdGaussian (Drivers J)) (stdGaussian (Drivers J)) :=
      ⟨T.continuous.measurable, stdGaussian_map T⟩
    simp only [GaussianVarianceGrid.reversePotential]
    apply congrArg (fun v => Real.log v / G.mass (K - n))
    let f (y : Drivers J) :=
      Real.exp (G.mass (K - n) * G.reversePotential θ n (G.replaceBlock (K - n) (T z) y))
    calc
      ∫ y, f y ∂stdGaussian (Drivers J) =
          ∫ y, f (T y) ∂stdGaussian (Drivers J) :=
        (hp.integral_comp T.toMeasurableEquiv.measurableEmbedding f).symm
      _ = _ := by
        apply integral_congr_ae
        exact ae_of_all _ fun y => by
          dsimp only [f, T]
          rw [replaceBlock_gauge, ih]

private theorem reversePotential_prefix (n : ℕ) (x y : Drivers J)
    (h : ∀ k, (G.block k).val + n ≤ K → x k = y k) :
    G.reversePotential θ n x = G.reversePotential θ n y := by
  induction n generalizing x y with
  | zero =>
    have heq : x = y := (WithLp.ext_iff 2).mpr (funext fun k => h k (by
      have hk := (G.block k).isLt
      omega))
    simp only [heq]
  | succ n ih =>
    simp only [GaussianVarianceGrid.reversePotential]
    apply congrArg (fun v => Real.log v / G.mass (K - n))
    apply integral_congr_ae
    refine ae_of_all _ fun u => ?_
    have heq := ih (G.replaceBlock (K - n) x u) (G.replaceBlock (K - n) y u) (fun k hk => by
      change (if (G.block k).val = K - n then u k else x k) =
        (if (G.block k).val = K - n then u k else y k)
      split_ifs with hkn
      · rfl
      · exact h k (by omega))
    simp only [heq]

private theorem node_gauge (i : Fin (K + 2)) (σ τ : QuantitativePaper.Configuration N)
    (z : Drivers J) :
    G.node θ i (spinGauge G σ τ z) = G.node θ i z :=
  reversePotential_gauge G θ σ τ _ z

private theorem node_shared_prefix (i j : Fin (K + 2)) (hji : j ≤ i) (z : PairDrivers J) :
    G.node θ j (G.secondPath i z) = G.node θ j (firstPath z) := by
  apply reversePotential_prefix
  intro k hk
  have hi : j.val ≤ i.val := hji
  have hj := j.isLt
  have hki : (G.block k).val < i.val := by omega
  change (if (G.block k).val < i.val then z (Sum.inl k) else z (Sum.inr k)) = z (Sum.inl k)
  rw [ite_eq_left hki]

private def suffixExchange (i : Fin (K + 2)) : (Fin J ⊕ Fin J) ≃ (Fin J ⊕ Fin J) :=
  Function.Involutive.toPerm
    (fun a => match a with
      | Sum.inl k => if (G.block k).val < i.val then Sum.inl k else Sum.inr k
      | Sum.inr k => if (G.block k).val < i.val then Sum.inr k else Sum.inl k)
    (by rintro (k | k) <;> by_cases h : (G.block k).val < i.val <;> simp [h])

private def pinExchange (i : Fin (K + 2)) (σ τ : QuantitativePaper.Configuration N) :
    PairDrivers J ≃ₗᵢ[ℝ] PairDrivers J :=
  signedPermutation (suffixExchange G i) (Sum.elim (gaugeCoefficient G σ τ) (gaugeCoefficient G σ τ))
    (by rintro (k | k) <;> exact gaugeCoefficient_sq G σ τ k)

private theorem pinExchange_paths (i : Fin (K + 2)) (σ τ : QuantitativePaper.Configuration N)
    (z : PairDrivers J) :
    firstPath (pinExchange G i σ τ z) = spinGauge G σ τ (G.secondPath i z) ∧
      G.secondPath i (pinExchange G i σ τ z) = spinGauge G σ τ (firstPath z) := by
  constructor
  · apply (WithLp.ext_iff 2).mpr
    funext k
    change pinExchange G i σ τ z (Sum.inl k) = spinGauge G σ τ (G.secondPath i z) k
    simp only [pinExchange, signedPermutation_apply, spinGauge_apply, Sum.elim_inl]
    change gaugeCoefficient G σ τ k * z (if (G.block k).val < i.val then Sum.inl k else Sum.inr k) =
      gaugeCoefficient G σ τ k * (if (G.block k).val < i.val then z (Sum.inl k) else z (Sum.inr k))
    by_cases h : (G.block k).val < i.val
    · simp only [ite_eq_left h]
    · simp only [ite_eq_right h]
  · apply (WithLp.ext_iff 2).mpr
    funext k
    change (if (G.block k).val < i.val then pinExchange G i σ τ z (Sum.inl k)
      else pinExchange G i σ τ z (Sum.inr k)) = spinGauge G σ τ (firstPath z) k
    by_cases h : (G.block k).val < i.val
    · simp only [ite_eq_left h, pinExchange, signedPermutation_apply, spinGauge_apply, Sum.elim_inl]
      change _ * z (if (G.block k).val < i.val then Sum.inl k else Sum.inr k) = _
      rw [ite_eq_left h]
      rfl
    · simp only [ite_eq_right h, pinExchange, signedPermutation_apply, spinGauge_apply, Sum.elim_inr]
      change _ * z (if (G.block k).val < i.val then Sum.inr k else Sum.inl k) = _
      rw [ite_eq_right h]
      rfl

private theorem pairLogWeight_exchange (i : Fin (K + 2)) (σ τ : QuantitativePaper.Configuration N)
    (z : PairDrivers J) :
    G.pairLogWeight θ i σ τ (pinExchange G i σ τ z) = G.pairLogWeight θ i σ τ z := by
  obtain ⟨h₁, h₂⟩ := pinExchange_paths G i σ τ z
  simp only [GaussianVarianceGrid.pairLogWeight, h₁, h₂, energy_gauge, node_gauge,
    spinExchange_left, spinExchange_right, node_shared_prefix G θ i i le_rfl]
  have hPre : (∑ j ∈ Finset.univ.filter (· < i), G.weight j * G.node θ j (G.secondPath i z)) =
      ∑ j ∈ Finset.univ.filter (· < i), G.weight j * G.node θ j (firstPath z) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [node_shared_prefix G θ i j (Finset.mem_filter.mp hj).2.le]
  have hSuf : (∑ j ∈ Finset.univ.filter (i < ·), G.weight j *
        (G.node θ j (G.secondPath i z) + G.node θ j (firstPath z))) =
      ∑ j ∈ Finset.univ.filter (i < ·), G.weight j *
        (G.node θ j (firstPath z) + G.node θ j (G.secondPath i z)) :=
    Finset.sum_congr rfl (fun j _ => congrArg (G.weight j * ·) (add_comm _ _))
  rw [hPre, hSuf]
  ring

private theorem contrast_exchange (i : Fin (K + 2)) (σ τ : QuantitativePaper.Configuration N)
    (z : PairDrivers J) :
    G.contrast θ i σ τ (pinExchange G i σ τ z) = -G.contrast θ i σ τ z := by
  obtain ⟨h₁, h₂⟩ := pinExchange_paths G i σ τ z
  simp only [GaussianVarianceGrid.contrast, GaussianVarianceGrid.energyDerivative,
    ← spinLinearForm_apply G (G.energyCoefficient θ)]
  rw [h₁, h₂, spinLinearForm_gauge, spinLinearForm_gauge, spinExchange_left, spinExchange_right]
  ring

end Symmetry

section Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private theorem integrable_volume_gaussian (a : ℝ) (ha : 0 < a) :
    Integrable (fun x : E => Real.exp (-a * ‖x‖ ^ 2)) := by
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
    (b := (a : ℂ)) (by simpa using ha) 0 (0 : E)
  simpa only [zero_mul, add_zero, Complex.norm_exp, ← Complex.ofReal_pow,
    ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re] using h.norm

private theorem posterior_measure_conditions {W : E → ℝ} (hW : BoundedDerivatives W)
    (L : E →L[ℝ] ℝ) (T : E ≃ₗᵢ[ℝ] E) (hWT : ∀ x, W (T x) = W x)
    (hLT : ∀ x, L (T x) = -L x) :
    let U := fun x : E => ‖x‖ ^ 2 / 2 - W x
    let V := fun x => U x + Real.log (∫ y, Real.exp (-U y))
    let P := posteriorDensityMeasure V
    IsProbabilityMeasure P ∧ MemLp L 2 P ∧ (∫ x, L x ∂P) = 0 := by
  let U (x : E) := ‖x‖ ^ 2 / 2 - W x
  let Z := ∫ y, Real.exp (-U y)
  let V (x : E) := U x + Real.log Z
  let P := posteriorDensityMeasure V
  change IsProbabilityMeasure P ∧ MemLp L 2 P ∧ (∫ x, L x ∂P) = 0
  obtain ⟨C, hC⟩ := hW.lipschitz
  let D₀ := W 0 + (C : ℝ) ^ 2
  have hbound (x : E) : -U x ≤ D₀ - ‖x‖ ^ 2 / 4 := by
    have hd := hC.dist_le_mul x 0
    rw [Real.dist_eq, dist_zero_right] at hd
    have hWx := (le_abs_self _).trans hd
    dsimp only [U, D₀]
    nlinarith [sq_nonneg (‖x‖ / 2 - (C : ℝ))]
  have hUc : Continuous U := quadratic_smooth.continuous.sub hW.1.continuous
  have hUi : Integrable (fun x => Real.exp (-U x)) := by
    refine ((integrable_volume_gaussian (E := E) (1 / 4) (by norm_num)).const_mul
      (Real.exp D₀)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add, Real.exp_le_exp]
    linarith only [hbound x]
  have hZ : 0 < Z := integral_exp_pos hUi
  have hVc : Continuous V := hUc.add continuous_const
  have hDensity : (fun x => Real.exp (-V x)) = fun x => Z⁻¹ * Real.exp (-U x) := by
    funext x
    change Real.exp (-(U x + Real.log Z)) = _
    rw [neg_add, Real.exp_add, Real.exp_neg (Real.log Z), Real.exp_log hZ, mul_comm]
  have hVi : Integrable (fun x => Real.exp (-V x)) := by
    rw [hDensity]
    exact hUi.const_mul _
  have hm : Measurable (fun x => ENNReal.ofReal (Real.exp (-V x))) := by fun_prop
  have hfin : ∀ᵐ x ∂(volume : Measure E), ENNReal.ofReal (Real.exp (-V x)) < ⊤ :=
    ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  refine ⟨⟨?_⟩, ?_, ?_⟩
  · change volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))) univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hVi (ae_of_all _ fun _ => (Real.exp_pos _).le),
      hDensity, integral_const_mul]
    change ENNReal.ofReal (Z⁻¹ * Z) = 1
    rw [inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]
  · apply (memLp_two_iff_integrable_sq L.continuous.aestronglyMeasurable).2
    rw [show P = volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x))) by rfl,
      integrable_withDensity_iff_integrable_smul' hm hfin]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    let D := D₀ - Real.log Z
    let A := 8 * ‖L‖ ^ 2
    have hVbound (x : E) : -V x ≤ D - ‖x‖ ^ 2 / 4 := by
      dsimp only [V, D]
      linarith only [hbound x]
    have hmoment (x : E) : (L x) ^ 2 ≤ A * Real.exp (‖x‖ ^ 2 / 8) := by
      calc
        (L x) ^ 2 = ‖L x‖ ^ 2 := by simp [Real.norm_eq_abs]
        _ ≤ (‖L‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm x) _
        _ = A * (‖x‖ ^ 2 / 8) := by dsimp only [A]; ring
        _ ≤ A * Real.exp (‖x‖ ^ 2 / 8) := by
          apply mul_le_mul_of_nonneg_left _ (by dsimp only [A]; positivity)
          linarith only [Real.add_one_le_exp (‖x‖ ^ 2 / 8)]
    have hcontL : Continuous (⇑L) := L.continuous
    refine ((integrable_volume_gaussian (E := E) (1 / 8) (by norm_num)).const_mul
      (A * Real.exp D)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    calc
      ‖Real.exp (-V x) * (L x) ^ 2‖ = Real.exp (-V x) * (L x) ^ 2 :=
        Real.norm_of_nonneg (by positivity)
      _ ≤ Real.exp (D - ‖x‖ ^ 2 / 4) * (A * Real.exp (‖x‖ ^ 2 / 8)) :=
        mul_le_mul (Real.exp_le_exp.mpr (hVbound x)) (hmoment x) (sq_nonneg _) (Real.exp_pos _).le
      _ = A * Real.exp ((D - ‖x‖ ^ 2 / 4) + ‖x‖ ^ 2 / 8) := by rw [Real.exp_add]; ring
      _ = A * Real.exp (D + (-(1 / 8) * ‖x‖ ^ 2)) := by
        rw [show (D - ‖x‖ ^ 2 / 4) + ‖x‖ ^ 2 / 8 = D + (-(1 / 8) * ‖x‖ ^ 2) by ring]
      _ = _ := by
        rw [Real.exp_add]
        exact (mul_assoc A _ _).symm
  · have hVT (x : E) : V (T x) = V x := by simp only [V, U, T.norm_map, hWT]
    let F (x : E) := Real.exp (-V x) * L x
    have hFT (x : E) : F (T x) = -F x := by simp only [F, hVT, hLT, mul_neg]
    have h := T.measurePreserving.integral_comp T.toMeasurableEquiv.measurableEmbedding F
    have hneg : (∫ x, F (T x)) = ∫ x, -F x := integral_congr_ae (ae_of_all _ hFT)
    rw [hneg, integral_neg] at h
    change (∫ x, L x ∂volume.withDensity (fun x => ENNReal.ofReal (Real.exp (-V x)))) = 0
    rw [integral_withDensity_eq_integral_toReal_smul hm hfin]
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    change (∫ x, F x) = 0
    linarith

end Density

public theorem affineVarianceConcavityNormalizedPosteriorHessian_of_deps :
    SKUpper.AffineVarianceConcavityNormalizedPosteriorHessianStatement := by
  intro N J K G θ _ i σ τ
  dsimp only
  let L := contrastCLM G θ i σ τ
  have hL : (⇑L) = G.contrast θ i σ τ := funext (contrastCLM_eq G θ i σ τ)
  rw [← hL]
  obtain ⟨hsmooth, hconcave⟩ := pairLogWeight_regular G θ i σ τ
  have hcurv := posterior_curvature hsmooth hconcave
    (Real.log (∫ y, Real.exp (-G.pinEnergy θ i σ τ y)))
  have hmeasure := posterior_measure_conditions hsmooth L (pinExchange G i σ τ)
    (pairLogWeight_exchange G θ i σ τ) (by simpa only [hL] using contrast_exchange G θ i σ τ)
  exact ⟨hmeasure.1, hcurv.1, hcurv.2.1, hcurv.2.2, hmeasure.2.1, hmeasure.2.2⟩

end SKUpper
