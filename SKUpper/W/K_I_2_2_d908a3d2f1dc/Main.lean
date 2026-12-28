module
public import SKUpper.Statements.I.AffineVarianceConcavityParts
import Mathlib.Probability.Distributions.Gaussian.Fernique

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators NNReal RealInnerProductSpace

namespace SKUpper
open GaussianVarianceGrid

private abbrev E (ι : Type*) := EuclideanSpace ℝ ι
private abbrev γ (ι : Type*) [Fintype ι] := stdGaussian (E ι)

private def ExponentialGrowth {X : Type*} [NormedAddCommGroup X] (f : X → ℝ) : Prop :=
  Continuous f ∧ ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ x, ‖f x‖ ≤ A * Real.exp (B * ‖x‖)

private def ExponentialMoments {X : Type*} [Norm X] [MeasurableSpace X] (μ : Measure X) : Prop :=
  ∀ b : ℝ, Integrable (fun x => Real.exp (b * ‖x‖)) μ

private theorem gaussianMoments (ι : Type*) [Fintype ι] : ExponentialMoments (γ ι) := by
  intro b
  obtain ⟨ε, hε, h⟩ := IsGaussian.exists_integrable_exp_sq (γ ι)
  refine (h.const_mul (Real.exp (b ^ 2 / ε))).mono' (by fun_prop) (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have he : ε * (b ^ 2 / ε) = b ^ 2 := by field_simp
  nlinarith [sq_nonneg (ε * ‖x‖ - b), mul_pos hε hε,
    mul_nonneg hε.le (sq_nonneg b),
    mul_nonneg hε.le (sq_nonneg (ε * ‖x‖ - b))]

private theorem ExponentialMoments.prod {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] [MeasurableSpace X] [MeasurableSpace Y]
    [BorelSpace X] [BorelSpace Y] {μ : Measure X} {ν : Measure Y} [SFinite ν]
    (hμ : ExponentialMoments μ) (hν : ExponentialMoments ν) :
    ExponentialMoments (μ.prod ν) := by
  intro b
  apply ((hμ |b|).mul_prod (hν |b|)).mono'
  · apply Measurable.aestronglyMeasurable
    exact Real.continuous_exp.measurable.comp
      (measurable_const.mul ((measurable_norm.comp measurable_fst).max
        (measurable_norm.comp measurable_snd)))
  · exact .of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      calc
        b * ‖x‖ ≤ |b| * ‖x‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
        _ ≤ |b| * ‖x.1‖ + |b| * ‖x.2‖ := by
          rw [← mul_add, Prod.norm_def]
          gcongr
          exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

section Growth
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]

private theorem ExponentialGrowth.integrable [MeasurableSpace X] [BorelSpace X]
    {f : X → ℝ} {μ : Measure X} (hf : ExponentialGrowth f) (hμ : ExponentialMoments μ) :
    Integrable f μ := by
  obtain ⟨hc, A, B, _, _, h⟩ := hf
  exact ((hμ B).const_mul A).mono' hc.aestronglyMeasurable (.of_forall h)

private theorem ExponentialGrowth.const (c : ℝ) : ExponentialGrowth (fun _ : X => c) :=
  ⟨continuous_const, ‖c‖, 0, norm_nonneg _, le_rfl, fun x => by simp⟩

private theorem ExponentialGrowth.add {f g : X → ℝ} (hf : ExponentialGrowth f)
    (hg : ExponentialGrowth g) : ExponentialGrowth (fun x => f x + g x) := by
  obtain ⟨hf, A, B, hA, hB, bF⟩ := hf
  obtain ⟨hg, C, D, hC, hD, bG⟩ := hg
  refine ⟨hf.add hg, A + C, B + D, by positivity, by positivity, fun x => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((bF x).trans (by gcongr; linarith))
    ((bG x).trans (by gcongr; linarith)))

private theorem ExponentialGrowth.neg {f : X → ℝ} (hf : ExponentialGrowth f) :
    ExponentialGrowth (fun x => -f x) := by
  obtain ⟨hc, A, B, hA, hB, h⟩ := hf
  exact ⟨hc.neg, A, B, hA, hB, fun x => by simpa using h x⟩

private theorem ExponentialGrowth.sub {f g : X → ℝ} (hf : ExponentialGrowth f)
    (hg : ExponentialGrowth g) : ExponentialGrowth (fun x => f x - g x) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem ExponentialGrowth.mul {f g : X → ℝ} (hf : ExponentialGrowth f)
    (hg : ExponentialGrowth g) : ExponentialGrowth (fun x => f x * g x) := by
  obtain ⟨hf, A, B, hA, hB, bF⟩ := hf
  obtain ⟨hg, C, D, hC, hD, bG⟩ := hg
  refine ⟨hf.mul hg, A * C, B + D, by positivity, by positivity, fun x => ?_⟩
  rw [norm_mul, add_mul, Real.exp_add, mul_mul_mul_comm A C]
  exact mul_le_mul (bF x) (bG x) (norm_nonneg _) (by positivity)

private theorem ExponentialGrowth.sq {f : X → ℝ} (hf : ExponentialGrowth f) :
    ExponentialGrowth (fun x => f x ^ 2) := by simpa only [pow_two] using hf.mul hf

private theorem ExponentialGrowth.sum {ι : Type*} (s : Finset ι) (f : ι → X → ℝ)
    (h : ∀ i ∈ s, ExponentialGrowth (f i)) : ExponentialGrowth (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ExponentialGrowth.const (X := X) 0)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem ExponentialGrowth.prod {ι : Type*} (s : Finset ι) (f : ι → X → ℝ)
    (h : ∀ i ∈ s, ExponentialGrowth (f i)) : ExponentialGrowth (fun x => ∏ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (ExponentialGrowth.const (X := X) 1)
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self ..)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem lipschitz_norm_bound {g : X → Y} {C : ℝ≥0}
    (hg : LipschitzWith C g) (x : X) : ‖g x‖ ≤ ‖g 0‖ + (C : ℝ) * ‖x‖ := by
  have h : ‖g x - g 0‖ ≤ (C : ℝ) * ‖x‖ := by
    simpa [dist_eq_norm] using hg.dist_le_mul x 0
  calc
    ‖g x‖ = ‖g 0 + (g x - g 0)‖ := by rw [add_comm, sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add_right h _)

private theorem ExponentialGrowth.comp {f : Y → ℝ} {g : X → Y} {C : ℝ≥0}
    (hf : ExponentialGrowth f) (hg : LipschitzWith C g) :
    ExponentialGrowth (fun x => f (g x)) := by
  obtain ⟨hf, A, B, hA, hB, bF⟩ := hf
  refine ⟨hf.comp hg.continuous, A * Real.exp (B * ‖g 0‖), B * C, by positivity,
    by positivity, fun x => (bF _).trans ?_⟩
  have hb : ‖g x‖ ≤ ‖g 0‖ + (C : ℝ) * ‖x‖ := by
    simpa using lipschitz_norm_bound hg x
  rw [mul_assoc, ← Real.exp_add, mul_assoc B, ← mul_add]
  gcongr

private theorem expGrowth_of_lipschitz {f : X → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) : ExponentialGrowth (fun x => Real.exp (f x)) := by
  refine ⟨Real.continuous_exp.comp hf.continuous, Real.exp ‖f 0‖, C, by positivity,
    by positivity, fun x => ?_⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans (lipschitz_norm_bound hf x))

private theorem expGrowth_of_scaled_lipschitz {f : X → ℝ} {C : ℝ≥0}
    (hf : LipschitzWith C f) (c : ℝ) : ExponentialGrowth (fun x => Real.exp (c * f x)) :=
  expGrowth_of_lipschitz (by
    simpa [Function.comp_def, smul_eq_mul] using (lipschitzWith_smul c).comp hf)

private theorem growth_of_lipschitz {f : X → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    ExponentialGrowth f := by
  refine ⟨hf.continuous, (‖f 0‖ + C), 1, by positivity, zero_le_one, fun x => ?_⟩
  have h := lipschitz_norm_bound hf x
  have h1 : 1 ≤ Real.exp ‖x‖ := Real.one_le_exp (norm_nonneg _)
  have h2 : ‖x‖ ≤ Real.exp ‖x‖ := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  rw [one_mul, add_mul]
  exact h.trans (add_le_add (le_mul_of_one_le_right (norm_nonneg _) h1) (by gcongr))

end Growth

section Marginal
variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [MeasurableSpace Y] [BorelSpace Y]

private theorem ExponentialGrowth.marginal {f : X × Y → ℝ} {μ : Measure Y}
    (hf : ExponentialGrowth f) (hm : ExponentialMoments μ) :
    ExponentialGrowth (fun x => ∫ y, f (x, y) ∂μ) := by
  obtain ⟨hc, A, B, hA, hB, hb⟩ := hf
  have hbound (x : X) (y : Y) :
      ‖f (x, y)‖ ≤ (A * Real.exp (B * ‖x‖)) * Real.exp (B * ‖y‖) := by
    rw [mul_assoc, ← Real.exp_add, ← mul_add]
    refine (hb _).trans ?_
    gcongr
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  have hI (x : X) : Integrable (fun y => f (x, y)) μ :=
    ((hm B).const_mul (A * Real.exp (B * ‖x‖))).mono'
      (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (.of_forall (hbound x))
  refine ⟨?_, A * (∫ y, Real.exp (B * ‖y‖) ∂μ), B,
    mul_nonneg hA (integral_nonneg fun _ => (Real.exp_pos _).le), hB, fun x => ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    apply continuousAt_of_dominated
      (Filter.Eventually.of_forall fun z => (hI z).aestronglyMeasurable)
      (bound := fun y => (A * Real.exp (B * (‖x‖ + 1))) * Real.exp (B * ‖y‖))
    · filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with z hz
      refine .of_forall fun y => (hbound z y).trans ?_
      have hn : ‖z‖ ≤ ‖x‖ + 1 := by
        rw [Metric.mem_ball, dist_eq_norm] at hz
        calc
          ‖z‖ = ‖x + (z - x)‖ := by rw [add_comm, sub_add_cancel]
          _ ≤ _ := (norm_add_le _ _).trans (by linarith)
      gcongr
    · exact (hm B).const_mul _
    · exact .of_forall fun y => (hc.comp (continuous_id.prodMk continuous_const)).continuousAt
  · calc
      _ ≤ ∫ y, ‖f (x, y)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ y, (A * Real.exp (B * ‖x‖)) * Real.exp (B * ‖y‖) ∂μ :=
        integral_mono (hI x).norm ((hm B).const_mul _) (hbound x)
      _ = _ := by rw [integral_const_mul]; ring

end Marginal

private def selectCoords {ι κ : Type*} [Fintype ι] [Fintype κ] (r : κ → ι ⊕ ι) :
    E ι × E ι →L[ℝ] E κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => WithLp.toLp 2 fun k => Sum.elim p.1 p.2 (r k)
      map_add' := fun p q => by
        ext k
        change Sum.elim (p + q).1 (p + q).2 (r k) =
          Sum.elim p.1 p.2 (r k) + Sum.elim q.1 q.2 (r k)
        cases r k <;> rfl
      map_smul' := fun a p => by
        ext k
        change Sum.elim (a • p).1 (a • p).2 (r k) = a * Sum.elim p.1 p.2 (r k)
        cases r k <;> rfl }

private def merge {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    E ι × E ι →L[ℝ] E ι :=
  selectCoords (fun k => if p k then .inl k else .inr k)

private theorem merge_apply {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    (x y : E ι) (k : ι) : merge p (x, y) k = if p k then x k else y k := by
  change Sum.elim x y (if p k then .inl k else .inr k) = _
  split <;> rfl

private def joinDrivers (ι : Type*) [Fintype ι] : E ι × E ι →L[ℝ] E (ι ⊕ ι) :=
  selectCoords id

private abbrev rawGaussian (ι : Type*) [Fintype ι] : Measure (ι → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

private theorem merge_preserving {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p] :
    MeasurePreserving (merge p) ((γ ι).prod (γ ι)) (γ ι) := by
  let mix : (ι → ℝ) × (ι → ℝ) → (ι → ℝ) := fun z k => if p k then z.1 k else z.2 k
  have hm : Measurable mix := measurable_pi_iff.mpr fun k => by
    by_cases h : p k
    · simpa [mix, h, Function.comp_def] using (measurable_pi_apply k).comp measurable_fst
    · simpa [mix, h, Function.comp_def] using (measurable_pi_apply k).comp measurable_snd
  have hmix : ((rawGaussian ι).prod (rawGaussian ι)).map mix = rawGaussian ι := by
    refine (Measure.pi_eq fun s hs => ?_).symm
    rw [Measure.map_apply hm (MeasurableSet.pi countable_univ fun k _ => hs k)]
    have hpre : mix ⁻¹' (univ.pi s) =
        (univ.pi fun k => if p k then s k else univ) ×ˢ
        (univ.pi fun k => if p k then univ else s k) := by
      ext z
      simp only [mem_preimage, mem_univ_pi, mem_prod, mix]
      rw [← forall_and]
      apply forall_congr'
      intro k
      by_cases h : p k <;> simp [h]
    rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro k _
    by_cases h : p k <;> simp [h]
  have hlp : Measurable (WithLp.toLp 2 : (ι → ℝ) → E ι) := by fun_prop
  have hprod := Measure.map_prod_map (rawGaussian ι) (rawGaussian ι) hlp hlp
  rw [map_pi_eq_stdGaussian] at hprod
  refine ⟨(merge p).continuous.measurable, ?_⟩
  rw [hprod, Measure.map_map (merge p).continuous.measurable (hlp.prodMap hlp)]
  have heq : (merge p) ∘ Prod.map (WithLp.toLp 2) (WithLp.toLp 2) =
      WithLp.toLp 2 ∘ mix := by
    funext z
    ext k
    change merge p (WithLp.toLp 2 z.1, WithLp.toLp 2 z.2) k = mix z k
    rw [merge_apply]
  rw [heq, ← Measure.map_map hlp hm, hmix, map_pi_eq_stdGaussian]

private theorem joinDrivers_preserving (ι : Type*) [Fintype ι] :
    MeasurePreserving (joinDrivers ι) ((γ ι).prod (γ ι)) (γ (ι ⊕ ι)) := by
  let e := (MeasurableEquiv.sumPiEquivProdPi (fun _ : ι ⊕ ι => ℝ)).symm
  have he := (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : ι ⊕ ι => gaussianReal 0 1)).map_eq
  change ((rawGaussian ι).prod (rawGaussian ι)).map e = rawGaussian (ι ⊕ ι) at he
  have hlp : Measurable (WithLp.toLp 2 : (ι → ℝ) → E ι) := by fun_prop
  have hlp' : Measurable (WithLp.toLp 2 : (ι ⊕ ι → ℝ) → E (ι ⊕ ι)) := by fun_prop
  have hprod := Measure.map_prod_map (rawGaussian ι) (rawGaussian ι) hlp hlp
  rw [map_pi_eq_stdGaussian] at hprod
  refine ⟨(joinDrivers ι).continuous.measurable, ?_⟩
  rw [hprod, Measure.map_map (joinDrivers ι).continuous.measurable (hlp.prodMap hlp)]
  have heq : (joinDrivers ι) ∘ Prod.map (WithLp.toLp 2) (WithLp.toLp 2) =
      WithLp.toLp 2 ∘ e := by
    funext z
    ext k
    cases k <;> rfl
  rw [heq, ← Measure.map_map hlp' e.measurable, he, map_pi_eq_stdGaussian]

private theorem integral_preserving {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {g : X → Y} (hg : MeasurePreserving g μ ν)
    {f : Y → ℝ} (hf : AEStronglyMeasurable f ν) : (∫ x, f (g x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hg.map_eq, integral_map hg.aemeasurable (hg.map_eq ▸ hf)]

private theorem integral_merge {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    {f : E ι → ℝ} (hf : Integrable f (γ ι)) :
    (∫ z, f z ∂γ ι) = ∫ x, ∫ y, f (merge p (x, y)) ∂γ ι ∂γ ι := by
  rw [← integral_preserving (merge_preserving p) hf.aestronglyMeasurable]
  exact integral_prod _ ((merge_preserving p).integrable_comp_of_integrable hf)

private theorem integral_join_split {ι : Type*} [Fintype ι] (p : ι → Prop) [DecidablePred p]
    {f : E (ι ⊕ ι) → ℝ} (hf : ExponentialGrowth f) :
    (∫ z, f z ∂γ (ι ⊕ ι)) =
      ∫ a, ∫ b, ∫ c, f (joinDrivers ι (merge p (a, b), c)) ∂γ ι ∂γ ι ∂γ ι := by
  have h := hf.comp (joinDrivers ι).lipschitzWith
  have hm := gaussianMoments ι
  rw [← integral_preserving (joinDrivers_preserving ι) hf.1.aestronglyMeasurable]
  rw [integral_prod _ (h.integrable (hm.prod hm))]
  exact integral_merge p ((h.marginal hm).integrable hm)

private abbrev Spin (N : ℕ) := QuantitativePaper.Configuration N

private def score {ι : Type*} [Fintype ι] (a : ι → ℝ) : E ι →L[ℝ] ℝ :=
  (InnerProductSpace.toDual ℝ (E ι)) (WithLp.toLp 2 a)

private theorem score_apply {ι : Type*} [Fintype ι] (a : ι → ℝ) (x : E ι) :
    score a x = ∑ k, a k * x k := by
  simp [score, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, RCLike.inner_apply, mul_comm]

private theorem exp_integral_pos {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable (fun x => Real.exp (f x)) μ) :
    0 < ∫ x, Real.exp (f x) ∂μ := by
  apply (integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) hf).2
  simp [Function.support, Real.exp_ne_zero]

private theorem logSum_lipschitz {X S : Type*} [MetricSpace X] [Fintype S] [Nonempty S]
    (f : S → X → ℝ) (C : ℝ≥0) (hf : ∀ s, LipschitzWith C (f s)) :
    LipschitzWith C (fun x => Real.log (∑ s, Real.exp (f s x))) := by
  refine LipschitzWith.of_le_add_mul C fun x y => ?_
  have hp (z : X) : 0 < ∑ s, Real.exp (f s z) :=
    Finset.sum_pos (fun s _ => Real.exp_pos _) Finset.univ_nonempty
  have hle : (∑ s, Real.exp (f s x)) ≤
      (∑ s, Real.exp (f s y)) * Real.exp (C * dist x y) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun s _ => by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr ((hf s).le_add_mul x y)
  simpa [Real.log_mul (hp y).ne' (Real.exp_ne_zero _)] using Real.log_le_log (hp x) hle

private theorem logIntegral_lipschitz {X Y : Type*} [MetricSpace X] [MeasurableSpace Y]
    {μ : Measure Y} [IsProbabilityMeasure μ] (f : X → Y → ℝ) (C : ℝ≥0)
    {m : ℝ} (hm : 0 < m) (hf : ∀ y, LipschitzWith C (fun x => f x y))
    (hi : ∀ x, Integrable (fun y => Real.exp (m * f x y)) μ) :
    LipschitzWith C (fun x => Real.log (∫ y, Real.exp (m * f x y) ∂μ) / m) := by
  refine LipschitzWith.of_le_add_mul C fun x y => ?_
  have hle : (∫ w, Real.exp (m * f x w) ∂μ) ≤
      (∫ w, Real.exp (m * f y w) ∂μ) * Real.exp (m * (C * dist x y)) := by
    rw [← integral_mul_const]
    refine integral_mono (hi x) ((hi y).mul_const _) (fun w => ?_)
    rw [← Real.exp_add, ← mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ((hf w).le_add_mul x y) hm.le)
  have hh := Real.log_le_log (exp_integral_pos (hi x)) hle
  rw [Real.log_mul (exp_integral_pos (hi y)).ne' (Real.exp_ne_zero _), Real.log_exp] at hh
  apply (div_le_iff₀ hm).mpr
  rwa [add_mul, div_mul_cancel₀ _ hm.ne', mul_comm (C * dist x y)]

section Grid

variable {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ)

private theorem mass_pos (j : ℕ) : 0 < G.mass j :=
  G.oldMass.1.trans_le (G.monotoneMass (Nat.zero_le j))

private theorem energy_score : G.energy θ = fun z τ =>
    score (fun k => Real.sqrt (G.varianceAt θ k) * (G.character k).eval τ) z := by
  funext z τ
  simp only [energy, score_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem derivative_score (σ : Spin N) : (fun z => G.energyDerivative θ z σ) =
    score (fun k => G.energyCoefficient θ k * (G.character k).eval σ) := by
  funext z
  simp only [energyDerivative, score_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

private theorem replace_as_merge (i : ℕ) (x y : Drivers J) :
    G.replaceBlock i x y = merge (fun k => (G.block k).val ≠ i) (x, y) := by
  ext k
  rw [merge_apply]
  by_cases h : (G.block k).val = i <;> simp [replaceBlock, h]

private theorem suffix_as_merge (i : Fin (K + 2)) (x y : Drivers J) :
    G.suffixPath i x y = merge (fun k => (G.block k).val < i.val) (x, y) := by
  ext k
  rw [merge_apply]
  rfl

private theorem growth_along_suffix (i : Fin (K + 2)) (x : Drivers J) {f : Drivers J → ℝ}
    (hf : ExponentialGrowth f) : ExponentialGrowth (fun y => f (G.suffixPath i x y)) := by
  simp only [suffix_as_merge]
  exact hf.comp ((merge (fun k => (G.block k).val < i.val)).lipschitzWith.comp
    (LipschitzWith.prodMk_left x))

private theorem reverse_lipschitz (n : ℕ) :
    ∃ C : ℝ≥0, LipschitzWith C (G.reversePotential θ n) := by
  classical
  induction n with
  | zero =>
    let C : Spin N → ℝ≥0 := fun σ =>
      ‖score (fun k => Real.sqrt (G.varianceAt θ k) * (G.character k).eval σ)‖₊
    refine ⟨∑ σ, C σ, ?_⟩
    rw [reversePotential, energy_score G θ]
    apply logSum_lipschitz
    intro σ
    exact (ContinuousLinearMap.lipschitzWith _).weaken (Finset.single_le_sum (f := C)
      (fun _ _ => zero_le) (Finset.mem_univ σ))
  | succ n ih =>
    obtain ⟨C, hC⟩ := ih
    let L := merge (fun k : Fin J => (G.block k).val ≠ K - n)
    refine ⟨C * ‖L‖₊, ?_⟩
    simp only [reversePotential, replace_as_merge]
    change LipschitzWith (C * ‖L‖₊) (fun x =>
      Real.log (∫ y, Real.exp (G.mass (K - n) * G.reversePotential θ n (L (x, y)))
        ∂γ (Fin J)) / G.mass (K - n))
    apply logIntegral_lipschitz _ _ (mass_pos G _)
    · intro y
      simpa [Function.comp_def] using
        hC.comp (L.lipschitzWith.comp (LipschitzWith.prodMk_right y))
    · intro x
      have hf := hC.comp (L.lipschitzWith.comp (LipschitzWith.prodMk_left x))
      exact (expGrowth_of_scaled_lipschitz hf (G.mass (K - n))).integrable (gaussianMoments (Fin J))

private theorem reverse_congr (n : ℕ) (hn : n ≤ K + 1) (x y : Drivers J)
    (h : ∀ k : Fin J, (G.block k).val < K + 1 - n → x k = y k) :
    G.reversePotential θ n x = G.reversePotential θ n y := by
  induction n generalizing x y with
  | zero =>
    have he : x = y := by
      ext k
      exact h k (by simpa using (G.block k).isLt)
    rw [he]
  | succ n ih =>
    simp only [reversePotential]
    congr 2
    apply integral_congr_ae
    filter_upwards [] with z
    rw [ih (by omega) (G.replaceBlock (K - n) x z) (G.replaceBlock (K - n) y z)]
    intro k hk
    by_cases hkn : (G.block k).val = K - n
    · simp [replaceBlock, hkn]
    · simpa [replaceBlock, hkn] using h k (by omega)

private theorem node_congr (i : Fin (K + 2)) (x y : Drivers J)
    (h : ∀ k : Fin J, (G.block k).val < i.val → x k = y k) :
    G.node θ i x = G.node θ i y := by
  have hi : i.val ≤ K + 1 := by omega
  apply reverse_congr G θ _ (by omega) x y
  simpa [show K + 1 - (K + 1 - i.val) = i.val by omega] using h

private theorem node_exp_step (i : Fin (K + 2)) (hi : i.val < K + 1) (x : Drivers J) :
    Real.exp (G.mass i.val * G.node θ i x) =
      ∫ y, Real.exp (G.mass i.val * G.node θ ⟨i.val + 1, by omega⟩
        (G.replaceBlock i.val x y)) ∂γ (Fin J) := by
  have hn : K + 1 - i.val = (K + 1 - (i.val + 1)) + 1 := by omega
  have hk : K - (K + 1 - (i.val + 1)) = i.val := by omega
  simp only [node, hn, reversePotential, hk]
  rw [mul_div_cancel₀ _ (mass_pos G _).ne', Real.exp_log]
  obtain ⟨C, hC⟩ := reverse_lipschitz G θ (K + 1 - (i.val + 1))
  apply exp_integral_pos
  simp only [replace_as_merge]
  have hf := hC.comp
    ((merge (fun k => (G.block k).val ≠ i.val)).lipschitzWith.comp (LipschitzWith.prodMk_left x))
  exact (expGrowth_of_scaled_lipschitz hf (G.mass i.val)).integrable (gaussianMoments (Fin J))

private def suffixDensity (i : Fin (K + 2)) (z : Drivers J) (σ : Spin N) : ℝ :=
  Real.exp (G.energy θ z σ - G.mass i.val * G.node θ i z -
    ∑ j ∈ Finset.univ.filter (fun j => i < j), G.weight j * G.node θ j z)

private def prefixDensity (i : Fin (K + 2)) (z : Drivers J) : ℝ :=
  Real.exp (G.previousMass i * G.node θ i z -
    ∑ j ∈ Finset.univ.filter (fun j => j < i), G.weight j * G.node θ j z)

private theorem node_exp_growth (j : Fin (K + 2)) (c : ℝ) :
    ExponentialGrowth (fun z => Real.exp (c * G.node θ j z)) := by
  obtain ⟨C, hC⟩ := reverse_lipschitz G θ (K + 1 - j.val)
  exact expGrowth_of_scaled_lipschitz hC c

private theorem nodeSum_exp_growth (s : Finset (Fin (K + 2))) :
    ExponentialGrowth (fun z => Real.exp (-(∑ j ∈ s, G.weight j * G.node θ j z))) := by
  simp only [← Finset.sum_neg_distrib, Real.exp_sum]
  apply ExponentialGrowth.prod
  intro j _
  simpa only [neg_mul] using node_exp_growth G θ j (-G.weight j)

private theorem suffixDensity_growth (i : Fin (K + 2)) (σ : Spin N) :
    ExponentialGrowth (fun z => suffixDensity G θ i z σ) := by
  have he : ExponentialGrowth (fun z => Real.exp (G.energy θ z σ)) := by
    rw [energy_score G θ]
    exact expGrowth_of_lipschitz (ContinuousLinearMap.lipschitzWith _)
  simp only [suffixDensity, sub_eq_add_neg, ← neg_mul, Real.exp_add]
  exact (he.mul (node_exp_growth G θ i (-G.mass i.val))).mul (nodeSum_exp_growth G θ _)

private theorem suffix_eq (i : Fin (K + 2)) (z : Drivers J)
    (f : Drivers J → Spin N → ℝ) :
    G.prefixExpectation θ i z f =
      ∑ σ, ∫ y, f (G.suffixPath i z y) σ *
        suffixDensity G θ i (G.suffixPath i z y) σ ∂γ (Fin J) := rfl

private theorem suffix_same (i : Fin (K + 2)) (x y : Drivers J) (k : Fin J)
    (hk : (G.block k).val < i.val) : G.suffixPath i x y k = x k := by
  simp [suffixPath, hk]

private theorem suffix_congr (i : Fin (K + 2)) (x x' y : Drivers J)
    (h : ∀ k : Fin J, (G.block k).val < i.val → x k = x' k) :
    G.suffixPath i x y = G.suffixPath i x' y := by
  ext k
  by_cases hk : (G.block k).val < i.val
  · simp [suffixPath, hk, h k hk]
  · simp [suffixPath, hk]

private theorem prefix_congr (i : Fin (K + 2)) (x x' : Drivers J)
    (h : ∀ k : Fin J, (G.block k).val < i.val → x k = x' k)
    (f : Drivers J → Spin N → ℝ) :
    G.prefixExpectation θ i x f = G.prefixExpectation θ i x' f := by
  simp only [suffix_eq, suffix_congr G i x x' _ h]

private theorem sum_above_succ {n : ℕ} (i j : Fin n) (h : j.val = i.val + 1)
    (f : Fin n → ℝ) :
    ∑ k ∈ Finset.univ.filter (fun k => i < k), f k =
      f j + ∑ k ∈ Finset.univ.filter (fun k => j < k), f k := by
  classical
  have hi : i < j := by change i.val < j.val; omega
  have hji : j ∉ Finset.univ.filter (fun k => j < k) := by simp
  have hs : Finset.univ.filter (fun k => i < k) =
      insert j (Finset.univ.filter (fun k => j < k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [Fin.ext_iff]
    change i.val < k.val ↔ k.val = j.val ∨ j.val < k.val
    omega
  rw [hs, Finset.sum_insert hji]

private theorem suffixDensity_step (i j : Fin (K + 2)) (h : j.val = i.val + 1)
    (z : Drivers J) (σ : Spin N) :
    suffixDensity G θ i z σ =
      Real.exp (G.mass i.val * (G.node θ j z - G.node θ i z)) *
        suffixDensity G θ j z σ := by
  have hm : G.previousMass j = G.mass i.val := by simp [previousMass, h]
  unfold suffixDensity weight
  rw [sum_above_succ i j h, ← Real.exp_add, hm]
  congr 1
  ring

private theorem suffix_total (i : Fin (K + 2)) (x : Drivers J) :
    G.prefixExpectation θ i x (fun _ _ => 1) =
      ∫ y, ∑ σ, suffixDensity G θ i (G.suffixPath i x y) σ ∂γ (Fin J) := by
  simp only [suffix_eq, one_mul]
  rw [integral_finsetSum]
  intro σ _
  exact (growth_along_suffix G i x (suffixDensity_growth G θ i σ)).integrable (gaussianMoments _)

private theorem suffix_normalized (i : Fin (K + 2)) (x : Drivers J) :
    G.prefixExpectation θ i x (fun _ _ => 1) = 1 := by
  generalize hn : K + 1 - i.val = n
  induction n generalizing i x with
  | zero =>
    have hi : i.val = K + 1 := by omega
    have hempty : Finset.univ.filter (fun j : Fin (K + 2) => i < j) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hlt : i.val < j.val := (Finset.mem_filter.mp hj).2
      omega
    rw [suffix_total]
    have ht (z : Drivers J) : (∑ σ, suffixDensity G θ i z σ) = 1 := by
      simp only [suffixDensity, hi, G.spinMass, one_mul, hempty, Finset.sum_empty,
        sub_zero, node, Nat.sub_self, reversePotential, Real.exp_sub]
      have hp : 0 < ∑ σ : Spin N, Real.exp (G.energy θ z σ) :=
        Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
      rw [← Finset.sum_div, Real.exp_log hp, div_self hp.ne']
    simp only [ht, integral_const, probReal_univ, smul_eq_mul, one_mul]
  | succ n ih =>
    have hi : i.val < K + 1 := by omega
    let j : Fin (K + 2) := ⟨i.val + 1, by omega⟩
    have hj : j.val = i.val + 1 := rfl
    have hjn : K + 1 - j.val = n := by omega
    let f := fun y => ∑ σ, suffixDensity G θ i (G.suffixPath i x y) σ
    have hf : ExponentialGrowth f := by
      apply ExponentialGrowth.sum
      intro σ _
      exact growth_along_suffix G i x (suffixDensity_growth G θ i σ)
    rw [suffix_total]
    change (∫ y, f y ∂γ (Fin J)) = 1
    rw [integral_merge (fun k => (G.block k).val < j.val) (hf.integrable (gaussianMoments (Fin J)))]
    have hpath (y z : Drivers J) : G.suffixPath i x (merge (fun k => (G.block k).val < j.val) (y, z)) =
        G.suffixPath j (G.replaceBlock i.val x y) z := by
      ext k
      simp only [suffixPath, replaceBlock, merge_apply]
      split_ifs <;> first | rfl | omega
    have hnIt (y z : Drivers J) :
        G.node θ i (G.suffixPath j (G.replaceBlock i.val x y) z) = G.node θ i x := by
      apply node_congr G θ i
      intro k hk
      rw [suffix_same G j _ _ k (by omega)]
      simp [replaceBlock, show (G.block k).val ≠ i.val by omega]
    have hnNext (y z : Drivers J) :
        G.node θ j (G.suffixPath j (G.replaceBlock i.val x y) z) =
          G.node θ j (G.replaceBlock i.val x y) :=
      node_congr G θ j _ _ fun k hk => suffix_same G j _ _ k hk
    simp only [f, hpath, suffixDensity_step G θ i j hj, hnIt, hnNext,
      ← Finset.mul_sum, integral_const_mul, ← suffix_total, ih j _ hjn, mul_one]
    simp_rw [mul_sub, Real.exp_sub]
    rw [integral_div, ← node_exp_step G θ i hi x, div_self (Real.exp_ne_zero _)]

private theorem prefixDensity_growth (i : Fin (K + 2)) :
    ExponentialGrowth (prefixDensity G θ i) := by
  change ExponentialGrowth (fun z => prefixDensity G θ i z)
  simp only [prefixDensity, sub_eq_add_neg, Real.exp_add]
  exact (node_exp_growth G θ i (G.previousMass i)).mul (nodeSum_exp_growth G θ _)

private theorem prefixDensity_congr (i : Fin (K + 2)) (x y : Drivers J)
    (h : ∀ k : Fin J, (G.block k).val < i.val → x k = y k) :
    prefixDensity G θ i x = prefixDensity G θ i y := by
  unfold prefixDensity
  rw [node_congr G θ i x y h]
  congr 2
  apply Finset.sum_congr rfl
  intro j hj
  have hji : j.val < i.val := (Finset.mem_filter.mp hj).2
  rw [node_congr G θ j x y fun k hk => h k (hk.trans hji)]

private theorem sum_at_split {n : ℕ} (i : Fin n) (f : Fin n → ℝ) :
    (∑ j, f j) = (∑ j ∈ Finset.univ.filter (fun j => j < i), f j) + f i +
      ∑ j ∈ Finset.univ.filter (fun j => i < j), f j := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j < i)]
  have he : Finset.univ.filter (fun j => ¬j < i) =
      insert i (Finset.univ.filter fun j => i < j) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
    exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
  rw [he, Finset.sum_insert (by simp), add_assoc]

private theorem single_density (i : Fin (K + 2)) (z : Drivers J) (σ : Spin N) :
    Real.exp (G.energy θ z σ - ∑ j : Fin (K + 2), G.weight j * G.node θ j z) =
      prefixDensity G θ i z * suffixDensity G θ i z σ := by
  rw [sum_at_split i, prefixDensity, suffixDensity, ← Real.exp_add]
  simp only [weight]
  congr 1
  ring

private def projectCoords {ι κ : Type*} [Fintype ι] [Fintype κ] (r : κ → ι) :
    E ι →L[ℝ] E κ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => WithLp.toLp 2 fun k => z (r k)
      map_add' := fun _ _ => by ext k; rfl
      map_smul' := fun _ _ => by ext k; rfl }

private theorem growth_first {f : Drivers J → ℝ} (hf : ExponentialGrowth f) :
    ExponentialGrowth (fun z : PairDrivers J => f (firstPath z)) :=
  hf.comp (projectCoords (Sum.inl : Fin J → Fin J ⊕ Fin J)).lipschitzWith

private theorem growth_second (i : Fin (K + 2)) {f : Drivers J → ℝ}
    (hf : ExponentialGrowth f) :
    ExponentialGrowth (fun z : PairDrivers J => f (G.secondPath i z)) := by
  let L : PairDrivers J →L[ℝ] Drivers J :=
    projectCoords (fun k => if (G.block k).val < i.val then .inl k else .inr k)
  have e (z : PairDrivers J) : G.secondPath i z = L z := by
    ext k
    change (if (G.block k).val < i.val then z (.inl k) else z (.inr k)) =
      z (if (G.block k).val < i.val then .inl k else .inr k)
    by_cases hk : (G.block k).val < i.val
    · simp only [ite_eq_left hk]
    · simp only [ite_eq_right hk]
  simp only [e]
  exact hf.comp L.lipschitzWith

private theorem pair_density (i : Fin (K + 2)) (σ τ : Spin N) (z : PairDrivers J) :
    Real.exp (G.pairLogWeight θ i σ τ z) =
      prefixDensity G θ i (firstPath z) *
        suffixDensity G θ i (firstPath z) σ * suffixDensity G θ i (G.secondPath i z) τ := by
  have hnode : G.node θ i (G.secondPath i z) = G.node θ i (firstPath z) := by
    apply node_congr G θ i
    intro k hk
    simp [secondPath, firstPath, hk]
  simp only [pairLogWeight, prefixDensity, suffixDensity, hnode, ← Real.exp_add,
    mul_add, Finset.sum_add_distrib]
  congr 1
  ring

private theorem pair_density_growth (i : Fin (K + 2)) (σ τ : Spin N) :
    ExponentialGrowth (fun z => Real.exp (G.pairLogWeight θ i σ τ z)) := by
  simp only [pair_density]
  exact ((growth_first (prefixDensity_growth G θ i)).mul
    (growth_first (suffixDensity_growth G θ i σ))).mul (growth_second G i (suffixDensity_growth G θ i τ))

end Grid

section Expectations
variable {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ) (i : Fin (K + 2))

private def spinMoment (f : Drivers J → Spin N → ℝ) (σ : Spin N) (x : Drivers J) : ℝ :=
  ∫ y, f (G.suffixPath i x y) σ * suffixDensity G θ i (G.suffixPath i x y) σ ∂γ (Fin J)

private theorem spinMoment_growth {f : Drivers J → Spin N → ℝ} (σ : Spin N)
    (hf : ExponentialGrowth (fun z => f z σ)) :
    ExponentialGrowth (spinMoment G θ i f σ) := by
  unfold spinMoment
  simp only [suffix_as_merge]
  exact ((hf.mul (suffixDensity_growth G θ i σ)).comp
    (merge (fun k => (G.block k).val < i.val)).lipschitzWith).marginal (gaussianMoments (Fin J))

private theorem prefix_growth {f : Drivers J → Spin N → ℝ}
    (hf : ∀ σ, ExponentialGrowth (fun z => f z σ)) :
    ExponentialGrowth (fun z => G.prefixExpectation θ i z f) := by
  change ExponentialGrowth (fun z => ∑ σ, spinMoment G θ i f σ z)
  exact ExponentialGrowth.sum _ _ (fun σ _ => spinMoment_growth G θ i σ (hf σ))

private theorem prefixDensity_suffix (x y : Drivers J) :
    prefixDensity G θ i (G.suffixPath i x y) = prefixDensity G θ i x :=
  prefixDensity_congr G θ i _ _ (fun k hk => suffix_same G i x y k hk)

private theorem single_split (f : Drivers J → Spin N → ℝ)
    (hf : ∀ σ, ExponentialGrowth (fun z => f z σ)) :
    G.singleExpectation θ f =
      ∫ a, prefixDensity G θ i a * G.prefixExpectation θ i a f ∂γ (Fin J) := by
  unfold singleExpectation
  simp only [single_density G θ i]
  calc
    _ = ∑ σ, ∫ a, prefixDensity G θ i a * spinMoment G θ i f σ a ∂γ (Fin J) := by
      apply Finset.sum_congr rfl
      intro σ _
      rw [integral_merge (fun k => (G.block k).val < i.val)
        (((hf σ).mul ((prefixDensity_growth G θ i).mul (suffixDensity_growth G θ i σ))).integrable
          (gaussianMoments (Fin J)))]
      simp only [← suffix_as_merge, prefixDensity_suffix, spinMoment, ← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with a
      apply integral_congr_ae
      filter_upwards [] with b
      ring
    _ = _ := by
      change _ = ∫ a, prefixDensity G θ i a * (∑ σ, spinMoment G θ i f σ a) ∂γ (Fin J)
      simp only [Finset.mul_sum]
      rw [integral_finsetSum]
      intro σ _
      exact ((prefixDensity_growth G θ i).mul (spinMoment_growth G θ i σ (hf σ))).integrable
        (gaussianMoments (Fin J))

private theorem first_join (x y : Drivers J) : firstPath (joinDrivers (Fin J) (x, y)) = x := by
  ext k
  rfl

private theorem second_join_suffix (a b c : Drivers J) :
    G.secondPath i (joinDrivers (Fin J) (G.suffixPath i a b, c)) = G.suffixPath i a c := by
  ext k
  change (if (G.block k).val < i.val then G.suffixPath i a b k else c k) =
    (if (G.block k).val < i.val then a k else c k)
  split
  · exact suffix_same G i a b k (by assumption)
  · rfl

private theorem pair_product (f g : Drivers J → Spin N → ℝ)
    (hf : ∀ σ, ExponentialGrowth (fun z => f z σ))
    (hg : ∀ σ, ExponentialGrowth (fun z => g z σ)) :
    G.pairExpectation θ i (fun σ τ z => f (firstPath z) σ * g (G.secondPath i z) τ) =
      ∫ a, prefixDensity G θ i a * G.prefixExpectation θ i a f *
        G.prefixExpectation θ i a g ∂γ (Fin J) := by
  unfold pairExpectation
  let W := prefixDensity G θ i
  let F := spinMoment G θ i f
  let H := spinMoment G θ i g
  have growth_term (σ τ : Spin N) :
      ExponentialGrowth (fun a => W a * F σ a * H τ a) :=
    ((prefixDensity_growth G θ i).mul (spinMoment_growth G θ i σ (hf σ))).mul
      (spinMoment_growth G θ i τ (hg τ))
  calc
    _ = ∑ σ, ∑ τ, ∫ a, W a * F σ a * H τ a ∂γ (Fin J) := by
      apply Finset.sum_congr rfl
      intro σ _
      apply Finset.sum_congr rfl
      intro τ _
      rw [integral_join_split (fun k => (G.block k).val < i.val)
        (((growth_first (hf σ)).mul (growth_second G i (hg τ))).mul (pair_density_growth G θ i σ τ))]
      simp only [← suffix_as_merge, pair_density, first_join, second_join_suffix, prefixDensity_suffix]
      apply integral_congr_ae
      filter_upwards [] with a
      have h (b c : Drivers J) :
          f (G.suffixPath i a b) σ * g (G.suffixPath i a c) τ *
            (prefixDensity G θ i a * suffixDensity G θ i (G.suffixPath i a b) σ *
              suffixDensity G θ i (G.suffixPath i a c) τ) =
          (W a * (f (G.suffixPath i a b) σ * suffixDensity G θ i (G.suffixPath i a b) σ)) *
            (g (G.suffixPath i a c) τ * suffixDensity G θ i (G.suffixPath i a c) τ) := by ring
      simp only [h, integral_const_mul, integral_mul_const, F, H, spinMoment, W]
    _ = _ := by
      symm
      change (∫ a, W a * (∑ σ, F σ a) * (∑ τ, H τ a) ∂γ (Fin J)) = _
      have h (a : Drivers J) :
          W a * (∑ σ, F σ a) * (∑ τ, H τ a) = ∑ σ, ∑ τ, W a * F σ a * H τ a := by
        rw [show W a * (∑ σ, F σ a) = ∑ σ, W a * F σ a by simp only [Finset.mul_sum]]
        simp only [Finset.sum_mul, Finset.mul_sum]
        exact Finset.sum_comm
      simp only [h]
      rw [integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro σ _
        exact integral_finsetSum _ (fun τ _ => (growth_term σ τ).integrable (gaussianMoments (Fin J)))
      · intro σ _
        exact (ExponentialGrowth.sum _ _ (fun τ _ => growth_term σ τ)).integrable (gaussianMoments (Fin J))

private abbrev PairTest (N J : ℕ) := Spin N → Spin N → PairDrivers J → ℝ

private theorem pair_sum {ι : Type*} (s : Finset ι) (f : ι → PairTest N J)
    (hf : ∀ k ∈ s, ∀ σ τ, ExponentialGrowth (f k σ τ)) :
    G.pairExpectation θ i (fun σ τ z => ∑ k ∈ s, f k σ τ z) =
      ∑ k ∈ s, G.pairExpectation θ i (f k) := by
  simp only [pairExpectation, Finset.sum_mul]
  have h (σ τ : Spin N) :
      (∫ z, ∑ k ∈ s, f k σ τ z * Real.exp (G.pairLogWeight θ i σ τ z) ∂γ (Fin J ⊕ Fin J)) =
        ∑ k ∈ s, ∫ z, f k σ τ z * Real.exp (G.pairLogWeight θ i σ τ z) ∂γ (Fin J ⊕ Fin J) :=
    integral_finsetSum _ (fun k hk =>
      ((hf k hk σ τ).mul (pair_density_growth G θ i σ τ)).integrable (gaussianMoments _))
  simp only [h]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm

private theorem pair_add (f g : PairTest N J)
    (hf : ∀ σ τ, ExponentialGrowth (f σ τ)) (hg : ∀ σ τ, ExponentialGrowth (g σ τ)) :
    G.pairExpectation θ i (fun σ τ z => f σ τ z + g σ τ z) =
      G.pairExpectation θ i f + G.pairExpectation θ i g := by
  simp only [pairExpectation, add_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro τ _
  exact integral_add (((hf σ τ).mul (pair_density_growth G θ i σ τ)).integrable (gaussianMoments _))
    (((hg σ τ).mul (pair_density_growth G θ i σ τ)).integrable (gaussianMoments _))

private theorem pair_scale (f : PairTest N J) (c : ℝ) :
    G.pairExpectation θ i (fun σ τ z => c * f σ τ z) =
      c * G.pairExpectation θ i f := by
  simp only [pairExpectation, mul_assoc, integral_const_mul, Finset.mul_sum]

private theorem integral_prefixDensity :
    (∫ a, prefixDensity G θ i a ∂γ (Fin J)) = 1 := by
  have hh (j : Fin (K + 2)) :
      G.singleExpectation θ (fun _ _ => 1) = ∫ a, prefixDensity G θ j a ∂γ (Fin J) := by
    rw [single_split G θ j _ (fun _ => ExponentialGrowth.const 1)]
    simp only [suffix_normalized, mul_one]
  rw [← hh i, hh 0]
  have h (a : Drivers J) : prefixDensity G θ 0 a = 1 := by
    simp [prefixDensity, previousMass]
  simp only [h, integral_const, probReal_univ, smul_eq_mul, one_mul]

private theorem pair_one : G.pairExpectation θ i (fun _ _ _ => 1) = 1 := by
  simpa only [one_mul, suffix_normalized, mul_one, integral_prefixDensity] using
    pair_product G θ i (fun _ _ => 1) (fun _ _ => 1)
      (fun _ => ExponentialGrowth.const 1) (fun _ => ExponentialGrowth.const 1)

private abbrev SpinTest (N J : ℕ) := Drivers J → Spin N → ℝ

private def branchProduct (f g : SpinTest N J) : PairTest N J :=
  fun σ τ z => f (firstPath z) σ * g (G.secondPath i z) τ

private theorem branchProduct_growth (f g : SpinTest N J)
    (hf : ∀ σ, ExponentialGrowth (fun z => f z σ))
    (hg : ∀ σ, ExponentialGrowth (fun z => g z σ)) (σ τ : Spin N) :
    ExponentialGrowth (branchProduct G i f g σ τ) :=
  (growth_first (hf σ)).mul (growth_second G i (hg τ))

private theorem pair_secondMoment (f : SpinTest N J)
    (hf : ∀ σ, ExponentialGrowth (fun z => f z σ)) :
    G.pairExpectation θ i (fun σ τ z => (f (firstPath z) σ - f (G.secondPath i z) τ) ^ 2) =
      2 * ∫ a, prefixDensity G θ i a *
        (G.prefixExpectation θ i a (fun z σ => f z σ ^ 2) -
          (G.prefixExpectation θ i a f) ^ 2) ∂γ (Fin J) := by
  let f₂ : SpinTest N J := fun z σ => f z σ ^ 2
  let L := branchProduct G i f₂ (fun _ _ => 1)
  let R := branchProduct G i (fun _ _ => 1) f₂
  let B := branchProduct G i f f
  have hL := branchProduct_growth G i f₂ (fun _ _ => 1) (fun σ => (hf σ).sq)
    (fun _ => ExponentialGrowth.const 1)
  have hR := branchProduct_growth G i (fun _ _ => 1) f₂ (fun _ => ExponentialGrowth.const 1)
    (fun σ => (hf σ).sq)
  have hB := branchProduct_growth G i f f hf hf
  have he : (fun σ τ z => (f (firstPath z) σ - f (G.secondPath i z) τ) ^ 2) =
      fun σ τ z => (L σ τ z + R σ τ z) + (-2 : ℝ) * B σ τ z := by
    funext σ τ z
    dsimp [L, R, B, branchProduct, f₂]
    ring
  rw [he, pair_add G θ i _ _ (fun σ τ => (hL σ τ).add (hR σ τ))
      (fun σ τ => (ExponentialGrowth.const _).mul (hB σ τ)),
    pair_add G θ i L R hL hR, pair_scale]
  have hLp : G.pairExpectation θ i L = ∫ a, prefixDensity G θ i a *
      G.prefixExpectation θ i a f₂ * G.prefixExpectation θ i a (fun _ _ => 1) ∂γ (Fin J) :=
    pair_product G θ i f₂ (fun _ _ => 1) (fun σ => (hf σ).sq) (fun _ => ExponentialGrowth.const 1)
  have hRp : G.pairExpectation θ i R = ∫ a, prefixDensity G θ i a *
      G.prefixExpectation θ i a (fun _ _ => 1) * G.prefixExpectation θ i a f₂ ∂γ (Fin J) :=
    pair_product G θ i (fun _ _ => 1) f₂ (fun _ => ExponentialGrowth.const 1) (fun σ => (hf σ).sq)
  have hBp : G.pairExpectation θ i B = ∫ a, prefixDensity G θ i a *
      G.prefixExpectation θ i a f * G.prefixExpectation θ i a f ∂γ (Fin J) :=
    pair_product G θ i f f hf hf
  rw [hLp, hRp, hBp]
  simp only [suffix_normalized, mul_one]
  have hm := gaussianMoments (Fin J)
  have h₂ := ((prefixDensity_growth G θ i).mul (prefix_growth G θ i (fun σ => (hf σ).sq))).integrable hm
  have h₁ := ((prefixDensity_growth G θ i).mul (prefix_growth G θ i hf).sq).integrable hm
  simp_rw [mul_sub]
  rw [integral_sub h₂ h₁]
  simp only [f₂, pow_two, mul_assoc]
  ring

private theorem prefix_add (f g : SpinTest N J) (x : Drivers J)
    (hf : ∀ σ, ExponentialGrowth (fun z => f z σ))
    (hg : ∀ σ, ExponentialGrowth (fun z => g z σ)) :
    G.prefixExpectation θ i x (fun z σ => f z σ + g z σ) =
      G.prefixExpectation θ i x f + G.prefixExpectation θ i x g := by
  simp only [suffix_eq, add_mul, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro σ _
  have h (F : SpinTest N J) (hF : ExponentialGrowth (fun z => F z σ)) :
      Integrable (fun y => F (G.suffixPath i x y) σ *
        suffixDensity G θ i (G.suffixPath i x y) σ) (γ (Fin J)) :=
    (growth_along_suffix G i x (hF.mul (suffixDensity_growth G θ i σ))).integrable (gaussianMoments _)
  exact integral_add (h f (hf σ)) (h g (hg σ))

private theorem prefix_scale (f : SpinTest N J) (x : Drivers J) (c : ℝ) :
    G.prefixExpectation θ i x (fun z σ => c * f z σ) =
      c * G.prefixExpectation θ i x f := by
  simp only [suffix_eq, mul_assoc, integral_const_mul, Finset.mul_sum]

private theorem prefix_on_prefix (g : Drivers J → ℝ) (x : Drivers J)
    (hg : ∀ y, g (G.suffixPath i x y) = g x) :
    G.prefixExpectation θ i x (fun z _ => g z) = g x := by
  calc
    _ = G.prefixExpectation θ i x (fun _ _ => g x * (1 : ℝ)) := by simp [suffix_eq, hg]
    _ = _ := by rw [prefix_scale, suffix_normalized, mul_one]

private theorem prefix_centered (f : SpinTest N J)
    (hf : ∀ σ, ExponentialGrowth (fun z => f z σ)) (x : Drivers J) :
    G.prefixExpectation θ i x (fun z σ => (f z σ - G.prefixExpectation θ i z f) ^ 2) =
      G.prefixExpectation θ i x (fun z σ => f z σ ^ 2) -
        (G.prefixExpectation θ i x f) ^ 2 := by
  let m := G.prefixExpectation θ i x f
  have hm (y : Drivers J) : G.prefixExpectation θ i (G.suffixPath i x y) f = m :=
    prefix_congr G θ i _ _ (fun k hk => suffix_same G i x y k hk) f
  have h (z : Drivers J) (σ : Spin N) :
      (f z σ - m) ^ 2 = (f z σ ^ 2 + m ^ 2 * 1) + ((-2 : ℝ) * m) * f z σ := by ring
  calc
    _ = G.prefixExpectation θ i x (fun z σ => (f z σ ^ 2 + m ^ 2 * 1) + ((-2 : ℝ) * m) * f z σ) := by
      rw [suffix_eq, suffix_eq]
      apply Finset.sum_congr rfl
      intro σ _
      apply integral_congr_ae
      filter_upwards [] with y
      rw [hm, h]
    _ = _ := by
      rw [prefix_add G θ i _ _ x
        (fun σ => (hf σ).sq.add (ExponentialGrowth.const _))
        (fun σ => (ExponentialGrowth.const _).mul (hf σ))]
      rw [prefix_add G θ i _ _ x (fun σ => (hf σ).sq) (fun _ => ExponentialGrowth.const _),
        prefix_scale, prefix_scale, suffix_normalized]
      change G.prefixExpectation θ i x (fun z σ => f z σ ^ 2) + m ^ 2 * 1 + -2 * m * m =
        G.prefixExpectation θ i x (fun z σ => f z σ ^ 2) - m ^ 2
      ring

private theorem pair_variance (f : SpinTest N J) (hf : ∀ σ, ExponentialGrowth (fun z => f z σ)) :
    G.pairExpectation θ i (fun σ τ z => (f (firstPath z) σ - f (G.secondPath i z) τ) ^ 2) =
    2 * G.singleExpectation θ (fun z σ => (f z σ - G.prefixExpectation θ i z f) ^ 2) := by
  rw [pair_secondMoment G θ i f hf,
    single_split G θ i _ (fun σ => ((hf σ).sub (prefix_growth G θ i hf)).sq)]
  simp only [prefix_centered G θ i f hf]

private theorem pair_sign_variance (f : Spin N → ℝ) (hf : ∀ σ, f σ ^ 2 = 1) :
    G.pairExpectation θ i (fun σ τ _ => (f σ - f τ) ^ 2) =
      2 * (1 - G.singleExpectation θ
        (fun z _ => (G.prefixExpectation θ i z (fun _ σ => f σ)) ^ 2)) := by
  let F : SpinTest N J := fun _ => f
  have hF : ∀ σ, ExponentialGrowth (fun z => F z σ) := fun σ => ExponentialGrowth.const _
  have hm := prefix_growth G θ i hF
  rw [show (fun σ τ (_ : PairDrivers J) => (f σ - f τ) ^ 2) =
      (fun σ τ z => (F (firstPath z) σ - F (G.secondPath i z) τ) ^ 2) from rfl,
    pair_secondMoment G θ i F hF, single_split G θ i _ (fun _ => hm.sq)]
  have h (a : Drivers J) : G.prefixExpectation θ i a (fun z _ => (G.prefixExpectation θ i z F) ^ 2) =
      (G.prefixExpectation θ i a F) ^ 2 := by
    apply prefix_on_prefix
    intro y
    rw [prefix_congr G θ i _ _ (fun k hk => suffix_same G i a y k hk) F]
  change _ = 2 * (1 - ∫ a, prefixDensity G θ i a *
    G.prefixExpectation θ i a (fun z _ => (G.prefixExpectation θ i z F) ^ 2) ∂γ (Fin J))
  simp only [h, show (fun z σ => F z σ ^ 2) = fun _ _ => 1 from funext fun _ => funext hf,
    suffix_normalized, mul_sub, mul_one]
  rw [integral_sub ((prefixDensity_growth G θ i).integrable (gaussianMoments _))
    (((prefixDensity_growth G θ i).mul hm.sq).integrable (gaussianMoments _)),
    integral_prefixDensity]
  ring

end Expectations

section Gradient
variable {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ) (i : Fin (K + 2))

private theorem character_sq (χ : GaussianSpinCharacter N) (σ : Spin N) : (χ.eval σ) ^ 2 = 1 := by
  cases χ with
  | constant => simp [GaussianSpinCharacter.eval]
  | site j => cases h : σ j <;> norm_num [GaussianSpinCharacter.eval, Paper.spinSign, h]
  | bond j k => cases h : σ j <;> cases h' : σ k <;>
      norm_num [GaussianSpinCharacter.eval, Paper.spinSign, h, h']

private def contrastCoefficients (σ τ : Spin N) : Fin J ⊕ Fin J → ℝ
  | .inl k => G.energyCoefficient θ k *
      ((G.character k).eval σ - if (G.block k).val < i.val then (G.character k).eval τ else 0)
  | .inr k => G.energyCoefficient θ k *
      (if (G.block k).val < i.val then 0 else -(G.character k).eval τ)

private theorem contrast_score (σ τ : Spin N) :
    G.contrast θ i σ τ = score (contrastCoefficients G θ i σ τ) := by
  funext z
  rw [score_apply, Fintype.sum_sum_type, contrast, energyDerivative, energyDerivative,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [firstPath, secondPath, contrastCoefficients, PiLp.toLp_apply]
  split_ifs <;> ring

private theorem gradient_sq (σ τ : Spin N) (z : PairDrivers J) :
    G.contrastGradientSq θ i σ τ z = ∑ k : Fin J, (G.energyCoefficient θ k) ^ 2 *
      (if (G.block k).val < i.val then ((G.character k).eval σ - (G.character k).eval τ) ^ 2 else 2) := by
  let a := contrastCoefficients G θ i σ τ
  have h : HasGradientAt (G.contrast θ i σ τ) (WithLp.toLp 2 a) z := by
    rw [contrast_score]
    exact (score a).hasFDerivAt
  rw [contrastGradientSq, h.gradient, EuclideanSpace.real_norm_sq_eq,
    Fintype.sum_sum_type, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro k _
  simp only [a, contrastCoefficients]
  by_cases hk : (G.block k).val < i.val
  · simp [hk, mul_pow]
  · simp [hk, mul_pow, character_sq, mul_two]

private theorem pair_constant (c : ℝ) : G.pairExpectation θ i (fun _ _ _ => c) = c := by
  simpa only [mul_one, pair_one] using pair_scale G θ i (fun _ _ _ => 1) c

private theorem gradient_expectation :
    G.pairExpectation θ i (G.contrastGradientSq θ i) =
      2 * ∑ k : Fin J, (G.energyCoefficient θ k) ^ 2 *
        (1 - if (G.block k).val < i.val then
          G.singleExpectation θ (fun z _ =>
            (G.prefixExpectation θ i z (fun _ σ => (G.character k).eval σ)) ^ 2)
        else 0) := by
  let T : Fin J → PairTest N J := fun k σ τ _ =>
    if (G.block k).val < i.val then ((G.character k).eval σ - (G.character k).eval τ) ^ 2 else 2
  let F : Fin J → PairTest N J := fun k σ τ z => (G.energyCoefficient θ k) ^ 2 * T k σ τ z
  have hEq : G.contrastGradientSq θ i = fun σ τ z => ∑ k, F k σ τ z :=
    funext fun σ => funext fun τ => funext (gradient_sq G θ i σ τ)
  rw [hEq, pair_sum G θ i Finset.univ F (fun k _ σ τ =>
    ExponentialGrowth.const (X := PairDrivers J) ((G.energyCoefficient θ k) ^ 2 * T k σ τ 0)),
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [show G.pairExpectation θ i (F k) = (G.energyCoefficient θ k) ^ 2 *
    G.pairExpectation θ i (T k) from pair_scale G θ i _ _]
  by_cases hk : (G.block k).val < i.val
  · simp only [T, ite_eq_left hk]
    rw [pair_sign_variance G θ i (fun σ => (G.character k).eval σ) (character_sq (G.character k))]
    ring
  · simp only [T, ite_eq_right hk, pair_constant, sub_zero, mul_one]
    ring

end Gradient

public theorem affineVarianceConcavityPrefixMartingaleOrthogonality_of_deps :
    AffineVarianceConcavityPrefixMartingaleOrthogonalityStatement := by
  intro N J K G θ _ i
  constructor
  · exact pair_variance G θ i (G.energyDerivative θ) (fun σ => by
      rw [derivative_score G θ σ]
      exact growth_of_lipschitz (ContinuousLinearMap.lipschitzWith _))
  · exact gradient_expectation G θ i

end SKUpper
