module
public import SKUpper.Statements.I.AffineVarianceConcavityParts
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology

namespace SKUpper
open GaussianVarianceGrid

private abbrev γ (J : ℕ) := stdGaussian (Drivers J)

private theorem integrable_exp_norm (J : ℕ) (c : ℝ) :
    Integrable (fun x : Drivers J => Real.exp (c * ‖x‖)) (γ J) := by
  obtain ⟨a, ha, hint⟩ := IsGaussian.exists_integrable_exp_sq (γ J)
  refine (hint.const_mul (Real.exp (c ^ 2 / a))).mono' (by fun_prop) ?_
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hh : 0 ≤ a * ‖x‖ ^ 2 + c ^ 2 / a - c * ‖x‖ := by
    apply nonneg_of_mul_nonneg_left _ ha
    have he : a * (c ^ 2 / a) = c ^ 2 := by field_simp
    nlinarith [sq_nonneg (a * ‖x‖ - c), mul_nonneg ha.le (sq_nonneg ‖x‖)]
  linarith

private def splice {J : ℕ} (p : Fin J → Prop) [DecidablePred p]
    (x y : Drivers J) : Drivers J :=
  WithLp.toLp 2 (fun k => if p k then x k else y k)

private theorem splice_apply {J : ℕ} (p : Fin J → Prop) [DecidablePred p]
    (x y : Drivers J) (k : Fin J) :
    splice p x y k = if p k then x k else y k := rfl

private theorem measurable_splice {J : ℕ} (p : Fin J → Prop) [DecidablePred p] :
    Measurable (fun xy : Drivers J × Drivers J => splice p xy.1 xy.2) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin J => ℝ)).measurable.comp
  apply Measurable.of_eval
  intro k
  by_cases h : p k <;> simp only [h, ite_true, ite_false] <;> fun_prop

private theorem norm_splice_le {J : ℕ} (p : Fin J → Prop) [DecidablePred p]
    (x y : Drivers J) : ‖splice p x y‖ ≤ ‖x‖ + ‖y‖ := by
  have h : ‖splice p x y‖ ^ 2 ≤ ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
    simp only [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib, splice_apply]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : p k <;> simp only [hk, ite_true, ite_false] <;>
      linarith [sq_nonneg (x k), sq_nonneg (y k)]
  nlinarith [norm_nonneg (splice p x y), norm_nonneg x, norm_nonneg y,
    mul_nonneg (norm_nonneg x) (norm_nonneg y)]

private theorem splice_preserving {J : ℕ} (p : Fin J → Prop) [DecidablePred p] :
    MeasurePreserving (fun xy : Drivers J × Drivers J => splice p xy.1 xy.2)
      ((γ J).prod (γ J)) (γ J) := by
  let μ := gaussianReal 0 1
  let P : Measure (Fin J → ℝ) := Measure.pi (fun _ => μ)
  let encode : (Fin J → ℝ) → Drivers J := WithLp.toLp 2
  let decode : Drivers J → (Fin J → ℝ) := WithLp.ofLp
  have hto : MeasurePreserving encode P (γ J) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have hfrom : Measurable decode := by fun_prop
  have hmap : (γ J).map decode = P := by
    rw [← hto.map_eq, Measure.map_map hfrom hto.measurable]
    exact Measure.map_id
  have hpair : MeasurePreserving (Prod.map decode decode) ((γ J).prod (γ J)) (P.prod P) :=
    ⟨hfrom.prodMap hfrom, by rw [← Measure.map_prod_map _ _ hfrom hfrom, hmap]⟩
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin J)
  have he : MeasurePreserving e.symm (P.prod P) (Measure.pi (fun _ => μ.prod μ)) :=
    (measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin J) (fun _ => μ)
      (fun _ => μ)).symm
  let select (k : Fin J) (v : ℝ × ℝ) := if p k then v.1 else v.2
  have hs : MeasurePreserving (fun v k => select k (v k))
      (Measure.pi (fun _ => μ.prod μ)) P := by
    apply measurePreserving_pi
    intro k
    by_cases hk : p k
    · simpa only [select, hk, ite_true] using (measurePreserving_fst (μ := μ) (ν := μ))
    · simpa only [select, hk, ite_false] using (measurePreserving_snd (μ := μ) (ν := μ))
  exact hto.comp (hs.comp (he.comp hpair))

private def LinearGrowth {J : ℕ} (U : Set ℝ) (f : ℝ → Drivers J → ℝ) : Prop :=
  (∀ t, Measurable (f t)) ∧ ∃ c : ℝ, 0 ≤ c ∧ ∀ t ∈ U, ∀ z, ‖f t z‖ ≤ c * (1 + ‖z‖)

private def ExpGrowth {J : ℕ} (U : Set ℝ) (f : ℝ → Drivers J → ℝ) : Prop :=
  (∀ t, Measurable (f t)) ∧ ∃ B C : ℝ, 0 ≤ B ∧ 0 ≤ C ∧
    ∀ t ∈ U, ∀ z, ‖f t z‖ ≤ B * Real.exp (C * ‖z‖)

private theorem LinearGrowth.add {J : ℕ} {U : Set ℝ} {f g : ℝ → Drivers J → ℝ}
    (hf : LinearGrowth U f) (hg : LinearGrowth U g) :
    LinearGrowth U (fun t z => f t z + g t z) := by
  obtain ⟨fm, a, ha, hfa⟩ := hf
  obtain ⟨gm, b, hb, hgb⟩ := hg
  refine ⟨fun t => (fm t).add (gm t), a + b, add_nonneg ha hb, fun t ht z => ?_⟩
  rw [add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hfa t ht z) (hgb t ht z))

private theorem LinearGrowth.neg {J : ℕ} {U : Set ℝ} {f : ℝ → Drivers J → ℝ}
    (hf : LinearGrowth U f) : LinearGrowth U (fun t z => -f t z) := by
  obtain ⟨fm, a, ha, hb⟩ := hf
  exact ⟨fun t => (fm t).neg, a, ha, fun t ht z => by simpa only [norm_neg] using hb t ht z⟩

private theorem LinearGrowth.sub {J : ℕ} {U : Set ℝ} {f g : ℝ → Drivers J → ℝ}
    (hf : LinearGrowth U f) (hg : LinearGrowth U g) :
    LinearGrowth U (fun t z => f t z - g t z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem LinearGrowth.const_mul {J : ℕ} {U : Set ℝ} {f : ℝ → Drivers J → ℝ}
    (hf : LinearGrowth U f) (c : ℝ) : LinearGrowth U (fun t z => c * f t z) := by
  obtain ⟨fm, a, ha, hb⟩ := hf
  refine ⟨fun t => (fm t).const_mul c, ‖c‖ * a, by positivity, fun t ht z => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb t ht z) (norm_nonneg _)

private theorem LinearGrowth.sum {J : ℕ} {U : Set ℝ} {ι : Type*} {s : Finset ι}
    {f : ι → ℝ → Drivers J → ℝ} (hf : ∀ i ∈ s, LinearGrowth U (f i)) :
    LinearGrowth U (fun t z => ∑ i ∈ s, f i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨fun _ => measurable_const, 0, le_rfl, by simp⟩
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem LinearGrowth.exp {J : ℕ} {U : Set ℝ} {f : ℝ → Drivers J → ℝ}
    (hf : LinearGrowth U f) : ExpGrowth U (fun t z => Real.exp (f t z)) := by
  obtain ⟨fm, c, hc, hb⟩ := hf
  refine ⟨fun t => (fm t).exp, Real.exp c, c, (Real.exp_pos _).le, hc, fun t ht z => ?_⟩
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hh := (le_abs_self (f t z)).trans (hb t ht z)
  linarith

private theorem LinearGrowth.toExp {J : ℕ} {U : Set ℝ} {f : ℝ → Drivers J → ℝ}
    (hf : LinearGrowth U f) : ExpGrowth U f := by
  obtain ⟨fm, c, hc, hb⟩ := hf
  refine ⟨fm, Real.exp c, c, (Real.exp_pos _).le, hc, fun t ht z => ?_⟩
  rw [← Real.exp_add, ← mul_one_add]
  exact (hb t ht z).trans (by linarith [Real.add_one_le_exp (c * (1 + ‖z‖))])

private theorem ExpGrowth.const {J : ℕ} {U : Set ℝ} (c : ℝ) :
    ExpGrowth (J := J) U (fun _ _ => c) :=
  ⟨fun _ => measurable_const, ‖c‖, 0, norm_nonneg _, le_rfl, by simp⟩

private theorem ExpGrowth.add {J : ℕ} {U : Set ℝ} {f g : ℝ → Drivers J → ℝ}
    (hf : ExpGrowth U f) (hg : ExpGrowth U g) :
    ExpGrowth U (fun t z => f t z + g t z) := by
  obtain ⟨fm, b, c, hb, hc, hfb⟩ := hf
  obtain ⟨gm, d, e, hd, he, hgd⟩ := hg
  refine ⟨fun t => (fm t).add (gm t), b + d, c + e, by positivity, by positivity, ?_⟩
  intro t ht z
  rw [add_mul (b := d)]
  refine (norm_add_le _ _).trans (add_le_add ((hfb t ht z).trans ?_) ((hgd t ht z).trans ?_))
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr; linarith)) hb
  · exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr; linarith)) hd

private theorem ExpGrowth.neg {J : ℕ} {U : Set ℝ} {f : ℝ → Drivers J → ℝ}
    (hf : ExpGrowth U f) : ExpGrowth U (fun t z => -f t z) := by
  obtain ⟨fm, b, c, hb, hc, hfb⟩ := hf
  exact ⟨fun t => (fm t).neg, b, c, hb, hc, fun t ht z => by simpa only [norm_neg] using hfb t ht z⟩

private theorem ExpGrowth.sub {J : ℕ} {U : Set ℝ} {f g : ℝ → Drivers J → ℝ}
    (hf : ExpGrowth U f) (hg : ExpGrowth U g) :
    ExpGrowth U (fun t z => f t z - g t z) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

private theorem ExpGrowth.mul {J : ℕ} {U : Set ℝ} {f g : ℝ → Drivers J → ℝ}
    (hf : ExpGrowth U f) (hg : ExpGrowth U g) :
    ExpGrowth U (fun t z => f t z * g t z) := by
  obtain ⟨fm, b, c, hb, hc, hfb⟩ := hf
  obtain ⟨gm, d, e, hd, he, hgd⟩ := hg
  refine ⟨fun t => (fm t).mul (gm t), b * d, c + e, by positivity, by positivity, ?_⟩
  intro t ht z
  rw [norm_mul, add_mul, Real.exp_add]
  calc
    _ ≤ (b * Real.exp (c * ‖z‖)) * (d * Real.exp (e * ‖z‖)) :=
      mul_le_mul (hfb t ht z) (hgd t ht z) (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem ExpGrowth.sum {J : ℕ} {U : Set ℝ} {ι : Type*} {s : Finset ι}
    {f : ι → ℝ → Drivers J → ℝ} (hf : ∀ i ∈ s, ExpGrowth U (f i)) :
    ExpGrowth U (fun t z => ∑ i ∈ s, f i t z) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using (ExpGrowth.const (J := J) (U := U) 0)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self ..)).add
      (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))

private theorem ExpGrowth.integrable {J : ℕ} {U : Set ℝ} {f : ℝ → Drivers J → ℝ}
    (hf : ExpGrowth U f) {t : ℝ} (ht : t ∈ U) : Integrable (f t) (γ J) := by
  obtain ⟨fm, b, c, _, _, hfb⟩ := hf
  exact ((integrable_exp_norm J c).const_mul b).mono' (fm t).aestronglyMeasurable
    (ae_of_all _ (hfb t ht))

private theorem ExpGrowth.comp_splice {J : ℕ} {U : Set ℝ} {f : ℝ → Drivers J → ℝ}
    (hf : ExpGrowth U f) (p : Fin J → Prop) [DecidablePred p] (x : Drivers J) :
    ExpGrowth U (fun t y => f t (splice p x y)) := by
  obtain ⟨fm, b, c, hb, hc, hfb⟩ := hf
  refine ⟨fun t => (fm t).comp ((measurable_splice p).comp (measurable_const.prodMk measurable_id)),
    b * Real.exp (c * ‖x‖), c, by positivity, hc, fun t ht y => ?_⟩
  rw [mul_assoc, ← Real.exp_add, ← mul_add]
  exact (hfb t ht _).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_splice_le p x y) hc)) hb)

private theorem ExpGrowth.integral_splice {J : ℕ} {U : Set ℝ} {f : ℝ → Drivers J → ℝ}
    (hf : ExpGrowth U f) (p : Fin J → Prop) [DecidablePred p] :
    ExpGrowth U (fun t x => ∫ y, f t (splice p x y) ∂γ J) := by
  obtain ⟨fm, b, c, hb, hc, hfb⟩ := hf
  let M := ∫ y : Drivers J, Real.exp (c * ‖y‖) ∂γ J
  have hM : 0 ≤ M := integral_nonneg (fun _ => (Real.exp_pos _).le)
  refine ⟨fun t => (((fm t).comp (measurable_splice p)).stronglyMeasurable.integral_prod_right').measurable,
    b * M, c, by positivity, hc, fun t ht x => ?_⟩
  have h := norm_integral_le_of_norm_le
    ((integrable_exp_norm J c).const_mul (b * Real.exp (c * ‖x‖)))
    (ae_of_all (γ J) (fun y => (hfb t ht (splice p x y)).trans (by
      change _ ≤ (b * Real.exp (c * ‖x‖)) * Real.exp (c * ‖y‖)
      rw [mul_assoc, ← Real.exp_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (norm_splice_le p x y) hc)) hb)))
  simpa only [integral_const_mul, mul_assoc, mul_comm M, M] using h

private theorem ExpGrowth.hasDerivAt_integral {J : ℕ} {U : Set ℝ}
    {f f' : ℝ → Drivers J → ℝ} (hf : ExpGrowth U f) (hf' : ExpGrowth U f')
    {t : ℝ} (ht : t ∈ U) (hU : U ∈ 𝓝 t)
    (hd : ∀ v ∈ U, ∀ y, HasDerivAt (fun u => f u y) (f' v y) v) :
    HasDerivAt (fun u => ∫ y, f u y ∂γ J) (∫ y, f' t y ∂γ J) t := by
  obtain ⟨fm', b, c, _, _, hb⟩ := hf'
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (Eventually.of_forall fun u => (hf.1 u).aestronglyMeasurable) (hf.integrable ht)
    (fm' t).aestronglyMeasurable (ae_of_all _ fun y v hv => hb v hv y)
    ((integrable_exp_norm J c).const_mul b) (ae_of_all _ fun y v hv => hd v hv y)).2

variable {N J K : ℕ} (G : GaussianVarianceGrid N J K)

private theorem variance_pos {t : ℝ} (ht : t ∈ Ioo G.left G.right)
    (k : Fin J) (hs : G.slope k ≠ 0) : 0 < G.varianceAt t k := by
  rcases lt_or_gt_of_ne hs with h | h
  · have hv : 0 ≤ G.intercept k + G.slope k * G.right :=
      G.nonnegativeVariance G.right ⟨G.orderedEndpoints, le_rfl⟩ k
    have hh := mul_pos_of_neg_of_neg h (sub_neg.mpr ht.2)
    dsimp [varianceAt]
    linarith
  · have hv : 0 ≤ G.intercept k + G.slope k * G.left :=
      G.nonnegativeVariance G.left ⟨le_rfl, G.orderedEndpoints⟩ k
    have hh := mul_pos h (sub_pos.mpr ht.1)
    dsimp [varianceAt]
    linarith

private theorem hasDerivAt_sqrt_variance (k : Fin J) {t : ℝ}
    (ht : t ∈ Ioo G.left G.right) :
    HasDerivAt (fun u => Real.sqrt (G.varianceAt u k)) (G.energyCoefficient t k) t := by
  by_cases h : G.slope k = 0
  · simpa [varianceAt, energyCoefficient, h] using
      (hasDerivAt_const t (Real.sqrt (G.intercept k)))
  · have hd : HasDerivAt (fun u => G.varianceAt u k) (G.slope k) t := by
      simpa [varianceAt] using
        ((hasDerivAt_id t).const_mul (G.slope k)).const_add (G.intercept k)
    simpa only [energyCoefficient, ite_eq_right h] using (hd.sqrt (variance_pos G ht k h).ne')

private def secondCoefficient (t : ℝ) (k : Fin J) : ℝ :=
  if G.slope k = 0 then 0 else
    -(G.energyCoefficient t k) ^ 2 / Real.sqrt (G.varianceAt t k)

private theorem hasDerivAt_energyCoefficient (k : Fin J) {t : ℝ}
    (ht : t ∈ Ioo G.left G.right) :
    HasDerivAt (fun u => G.energyCoefficient u k) (secondCoefficient G t k) t := by
  by_cases h : G.slope k = 0
  · simpa [secondCoefficient, energyCoefficient, h] using (hasDerivAt_const t (0 : ℝ))
  · have hs := Real.sqrt_pos.2 (variance_pos G ht k h)
    have hh := (hasDerivAt_const t (G.slope k)).div
      ((hasDerivAt_sqrt_variance G k ht).const_mul 2) (mul_ne_zero (by norm_num) hs.ne')
    simp only [energyCoefficient, secondCoefficient, ite_eq_right h] at hh ⊢
    convert hh using 1
    field_simp
    ring

private theorem hasDerivAt_energy {t : ℝ} (ht : t ∈ Ioo G.left G.right)
    (z : Drivers J) (σ : QuantitativePaper.Configuration N) :
    HasDerivAt (fun u => G.energy u z σ) (G.energyDerivative t z σ) t := by
  unfold energy energyDerivative
  exact HasDerivAt.fun_sum fun k _ =>
    ((hasDerivAt_sqrt_variance G k ht).mul_const (z k)).mul_const ((G.character k).eval σ)

private theorem hasDerivAt_energyDerivative {t : ℝ} (ht : t ∈ Ioo G.left G.right)
    (z : Drivers J) (σ : QuantitativePaper.Configuration N) :
    HasDerivAt (fun u => G.energyDerivative u z σ) (G.energySecondDerivative t z σ) t := by
  unfold energyDerivative energySecondDerivative
  apply HasDerivAt.fun_sum
  intro k _
  have hh := ((hasDerivAt_energyCoefficient G k ht).mul_const (z k)).mul_const
    ((G.character k).eval σ)
  by_cases h : G.slope k = 0 <;> simpa [secondCoefficient, h] using hh

private theorem linearGrowth_energy_sum {U V : Set ℝ} (hUV : U ⊆ V)
    (hV : IsCompact V) (c : ℝ → Fin J → ℝ) (a : Fin J → ℝ)
    (hc : ∀ k, ContinuousOn (fun t => c t k) V) :
    LinearGrowth (J := J) U (fun t z => ∑ k, c t k * z k * a k) := by
  apply LinearGrowth.sum
  intro k _
  obtain ⟨b, hb⟩ := hV.exists_bound_of_continuousOn (hc k)
  refine ⟨fun t => by fun_prop, |b| * ‖a k‖, by positivity, fun t ht z => ?_⟩
  have hck : ‖c t k‖ ≤ |b| := (hb t (hUV ht)).trans (le_abs_self b)
  have hzk : ‖z k‖ ≤ 1 + ‖z‖ :=
    (PiLp.norm_apply_le z k).trans (by linarith)
  simp only [norm_mul]
  calc
    _ ≤ (|b| * (1 + ‖z‖)) * ‖a k‖ := by gcongr
    _ = _ := by ring

private theorem energy_growths {U V : Set ℝ} (hUV : U ⊆ V)
    (hV : IsCompact V) (hV' : V ⊆ Ioo G.left G.right)
    (σ : QuantitativePaper.Configuration N) :
    LinearGrowth U (fun t z => G.energy t z σ) ∧
    LinearGrowth U (fun t z => G.energyDerivative t z σ) ∧
    LinearGrowth U (fun t z => G.energySecondDerivative t z σ) := by
  have hs (k : Fin J) : ContinuousOn (fun t => Real.sqrt (G.varianceAt t k)) V :=
    fun t ht => (hasDerivAt_sqrt_variance G k (hV' ht)).continuousAt.continuousWithinAt
  have hc (k : Fin J) : ContinuousOn (fun t => G.energyCoefficient t k) V :=
    fun t ht => (hasDerivAt_energyCoefficient G k (hV' ht)).continuousAt.continuousWithinAt
  have hb (k : Fin J) : ContinuousOn (fun t => secondCoefficient G t k) V := by
    by_cases h : G.slope k = 0
    · simp only [secondCoefficient, h, ite_true]
      exact continuousOn_const
    · simp only [secondCoefficient, ite_eq_right h]
      exact ((hc k).pow 2).neg.div (hs k) fun t ht =>
        (Real.sqrt_pos.2 (variance_pos G (hV' ht) k h)).ne'
  refine ⟨linearGrowth_energy_sum hUV hV _ _ hs, linearGrowth_energy_sum hUV hV _ _ hc, ?_⟩
  convert linearGrowth_energy_sum hUV hV _ (fun k => (G.character k).eval σ) hb using 3
  unfold energySecondDerivative secondCoefficient
  apply Finset.sum_congr rfl
  intro k _
  split <;> simp_all

private theorem mass_pos (i : ℕ) : 0 < G.mass i :=
  G.oldMass.1.trans_le (G.monotoneMass (Nat.zero_le i))

private theorem replaceBlock_eq_splice (i : ℕ) (x y : Drivers J) :
    G.replaceBlock i x y = splice (fun k => (G.block k).val ≠ i) x y := by
  ext k
  change (if (G.block k).val = i then y k else x k) =
    if (G.block k).val ≠ i then x k else y k
  by_cases hk : (G.block k).val = i <;> simp [hk]

private theorem linearGrowth_log_of_bounds {U : Set ℝ} {F : ℝ → Drivers J → ℝ}
    (hm : ∀ t, Measurable (F t)) {a l r : ℝ} (ha : 0 ≤ a)
    (hl : 0 < l) (hr : 0 < r)
    (hF : ∀ t ∈ U, ∀ x, Real.exp (-(a * (1 + ‖x‖))) * l ≤ F t x ∧
      F t x ≤ Real.exp (a * (1 + ‖x‖)) * r) :
    LinearGrowth U (fun t x => Real.log (F t x)) := by
  refine ⟨fun t => (hm t).log, a + |Real.log l| + |Real.log r|, by positivity, ?_⟩
  intro t ht x
  obtain ⟨h₁, h₂⟩ := hF t ht x
  have h₁' := Real.log_le_log (mul_pos (Real.exp_pos _) hl) h₁
  have h₂' := Real.log_le_log ((mul_pos (Real.exp_pos _) hl).trans_le h₁) h₂
  rw [Real.log_mul (Real.exp_ne_zero _) hl.ne', Real.log_exp] at h₁'
  rw [Real.log_mul (Real.exp_ne_zero _) hr.ne', Real.log_exp] at h₂'
  have hl' : |Real.log l| ≤ |Real.log l| * (1 + ‖x‖) := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (show 1 ≤ 1 + ‖x‖ by linarith [norm_nonneg x]) (abs_nonneg (Real.log l)))
  have hr' : |Real.log r| ≤ |Real.log r| * (1 + ‖x‖) := by
    simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left (show 1 ≤ 1 + ‖x‖ by linarith [norm_nonneg x]) (abs_nonneg (Real.log r)))
  change |Real.log (F t x)| ≤ _
  rw [abs_le]
  rw [add_mul, add_mul]
  have hl₀ : 0 ≤ |Real.log l| * (1 + ‖x‖) := by positivity
  have hr₀ : 0 ≤ |Real.log r| * (1 + ‖x‖) := by positivity
  constructor
  · linarith only [h₁', hl', neg_abs_le (Real.log l), hr₀]
  · linarith only [h₂', hr', le_abs_self (Real.log r), hl₀]

private theorem linearGrowth_log_splice {U : Set ℝ} {f : ℝ → Drivers J → ℝ}
    (hf : LinearGrowth U f) (p : Fin J → Prop) [DecidablePred p] :
    LinearGrowth U (fun t x => Real.log (∫ y, Real.exp (f t (splice p x y)) ∂γ J)) := by
  have hexp := hf.exp
  obtain ⟨fm, a, ha, hab⟩ := hf
  let l := ∫ y : Drivers J, Real.exp (-a * ‖y‖) ∂γ J
  let r := ∫ y : Drivers J, Real.exp (a * ‖y‖) ∂γ J
  have hl := integrable_exp_norm J (-a)
  have hr := integrable_exp_norm J a
  apply linearGrowth_log_of_bounds (hexp.integral_splice p).1 ha
    (show 0 < l from integral_exp_pos hl) (show 0 < r from integral_exp_pos hr)
  intro t ht x
  have hi := (hexp.comp_splice p x).integrable ht
  have hbound (y : Drivers J) : |f t (splice p x y)| ≤ a * (1 + ‖x‖) + a * ‖y‖ := by
    rw [← mul_add, add_assoc]
    exact (hab t ht _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl (1 : ℝ)) (norm_splice_le p x y)) ha)
  constructor
  · change Real.exp (-(a * (1 + ‖x‖))) * (∫ y : Drivers J, _ ∂γ J) ≤ _
    rw [← integral_const_mul]
    refine integral_mono (hl.const_mul _) hi fun y => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hbound y)).1])
  · change _ ≤ Real.exp (a * (1 + ‖x‖)) * (∫ y : Drivers J, _ ∂γ J)
    rw [← integral_const_mul]
    refine integral_mono hi (hr.const_mul _) fun y => ?_
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hbound y))

private theorem reversePotential_growth {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ)) (n : ℕ) :
    LinearGrowth U (fun t z => G.reversePotential t n z) := by
  classical
  induction n with
  | zero =>
    simp only [reversePotential]
    choose a ha hb using fun σ => (hE σ).2
    let A := ∑ σ, a σ
    have hA : 0 ≤ A := Finset.sum_nonneg (fun σ _ => ha σ)
    have hba (t) (ht : t ∈ U) (z) (σ) :
        |G.energy t z σ| ≤ A * (1 + ‖z‖) := by
      exact (hb σ t ht z).trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun ρ _ => ha ρ) (Finset.mem_univ σ)) (by positivity))
    let s : QuantitativePaper.Configuration N := Classical.choice inferInstance
    have hmeas := (ExpGrowth.sum (s := Finset.univ) fun σ _ => (hE σ).exp).1
    apply linearGrowth_log_of_bounds hmeas hA (by norm_num : 0 < (1 : ℝ))
      (show 0 < (Fintype.card (QuantitativePaper.Configuration N) : ℝ) by
        exact_mod_cast Fintype.card_pos)
    intro t ht z
    constructor
    · rw [mul_one]
      exact (Real.exp_le_exp.mpr (abs_le.mp (hba t ht z s)).1).trans
        (Finset.single_le_sum (fun σ _ => (Real.exp_pos (G.energy t z σ)).le)
          (Finset.mem_univ s))
    · calc
        _ ≤ ∑ _ : QuantitativePaper.Configuration N, Real.exp (A * (1 + ‖z‖)) :=
          Finset.sum_le_sum fun σ _ =>
            Real.exp_le_exp.mpr ((le_abs_self _).trans (hba t ht z σ))
        _ = _ := by simp [nsmul_eq_mul, mul_comm]
  | succ n ih =>
    simp only [reversePotential, replaceBlock_eq_splice, div_eq_mul_inv]
    simpa only [mul_comm] using
      (linearGrowth_log_splice (ih.const_mul (G.mass (K - n)))
        (fun k => (G.block k).val ≠ K - n)).const_mul (G.mass (K - n))⁻¹

private theorem node_growth {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ)) (i : Fin (K + 2)) :
    LinearGrowth U (fun t z => G.node t i z) :=
  reversePotential_growth G hE _

private theorem reversePotential_congr (t : ℝ) (n : ℕ) (hn : n ≤ K + 1)
    {x x' : Drivers J}
    (h : ∀ k : Fin J, (G.block k).val < K + 1 - n → x k = x' k) :
    G.reversePotential t n x = G.reversePotential t n x' := by
  induction n generalizing x x' with
  | zero =>
    have he : x = x' := by
      ext k
      exact h k (by simpa only [Nat.sub_zero] using (G.block k).isLt)
    rw [he]
  | succ n ih =>
    simp only [reversePotential]
    apply congrArg (fun a => Real.log a / G.mass (K - n))
    apply integral_congr_ae
    refine ae_of_all _ fun y => congrArg (fun a => Real.exp (G.mass (K - n) * a)) ?_
    apply ih (by omega)
    intro k hk
    change (if (G.block k).val = K - n then y k else x k) =
      if (G.block k).val = K - n then y k else x' k
    split
    · rfl
    · exact h k (by omega)

private theorem node_congr (t : ℝ) (i : Fin (K + 2)) {x x' : Drivers J}
    (h : ∀ k : Fin J, (G.block k).val < i.val → x k = x' k) :
    G.node t i x = G.node t i x' := by
  apply reversePotential_congr G t (K + 1 - i.val) (by omega)
  intro k hk
  have hi := i.isLt
  exact h k (by omega)

private theorem node_suffixPath (t : ℝ) {i j : Fin (K + 2)} (h : i ≤ j) (x y : Drivers J) :
    G.node t i (G.suffixPath j x y) = G.node t i x := by
  apply node_congr
  intro k hk
  change (if (G.block k).val < j.val then x k else y k) = x k
  have h' : i.val ≤ j.val := h
  simp [show (G.block k).val < j.val by omega]

private theorem node_last (t : ℝ) (i : Fin (K + 2)) (hi : i.val = K + 1)
    (x : Drivers J) :
    G.node t i x = Real.log (∑ σ, Real.exp (G.energy t x σ)) := by
  simp [node, hi, reversePotential]

private theorem node_step (t : ℝ) (i j : Fin (K + 2)) (hij : j.val = i.val + 1)
    (x : Drivers J) :
    G.node t i x = Real.log (∫ y, Real.exp
      (G.mass i.val * G.node t j (G.replaceBlock i.val x y)) ∂γ J) / G.mass i.val := by
  have hj := j.isLt
  have hlen : K + 1 - i.val = (K + 1 - j.val) + 1 := by omega
  have hindex : K - (K + 1 - j.val) = i.val := by omega
  simp only [node, hlen, reversePotential, hindex]

private theorem integral_splice {f : Drivers J → ℝ} (hf : Integrable f (γ J))
    (p : Fin J → Prop) [DecidablePred p] :
    (∫ x, ∫ y, f (splice p x y) ∂γ J ∂γ J) = ∫ z, f z ∂γ J := by
  have hp := splice_preserving p
  calc
    _ = ∫ xy, (f ∘ (fun xy => splice p xy.1 xy.2)) xy ∂((γ J).prod (γ J)) :=
      (integral_prod _ (hp.integrable_comp_of_integrable hf)).symm
    _ = _ := by
      have hm : AEStronglyMeasurable f
          (Measure.map (fun xy => splice p xy.1 xy.2) ((γ J).prod (γ J))) := by
        rw [hp.map_eq]
        exact hf.aestronglyMeasurable
      simpa only [hp.map_eq, Function.comp_apply] using (integral_map hp.aemeasurable hm).symm

private theorem suffix_integral_step {U : Set ℝ} {f : ℝ → Drivers J → ℝ}
    (hf : ExpGrowth U f) {t : ℝ} (ht : t ∈ U)
    (i j : Fin (K + 2)) (hij : j.val = i.val + 1) (x : Drivers J) :
    (∫ y, f t (G.suffixPath i x y) ∂γ J) =
      ∫ y, ∫ v, f t (G.suffixPath j (G.replaceBlock i.val x y) v) ∂γ J ∂γ J := by
  have he (y v : Drivers J) : G.suffixPath j (G.replaceBlock i.val x y) v =
      G.suffixPath i x (splice (fun k => (G.block k).val = i.val) y v) := by
    ext k
    change (if (G.block k).val < j.val then
      (if (G.block k).val = i.val then y k else x k) else v k) =
      if (G.block k).val < i.val then x k else
        (if (G.block k).val = i.val then y k else v k)
    split_ifs <;> first | rfl | omega
  simp_rw [he]
  exact (integral_splice ((hf.comp_splice (fun k => (G.block k).val < i.val) x).integrable ht) _).symm

private def tailLog (t : ℝ) (i : Fin (K + 2)) (z : Drivers J)
    (σ : QuantitativePaper.Configuration N) : ℝ :=
  G.energy t z σ - G.mass i.val * G.node t i z -
    ∑ j ∈ Finset.univ.filter (fun j => i < j), G.weight j * G.node t j z

private def pathLog (t : ℝ) (z : Drivers J) (σ : QuantitativePaper.Configuration N) : ℝ :=
  G.energy t z σ - ∑ i : Fin (K + 2), G.weight i * G.node t i z

private def pastLog (t : ℝ) (i : Fin (K + 2)) (z : Drivers J) : ℝ :=
  G.previousMass i * G.node t i z -
    ∑ j ∈ Finset.univ.filter (fun j => j < i), G.weight j * G.node t j z

private theorem tailLog_growth {U : Set ℝ} (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    (i : Fin (K + 2)) (σ : QuantitativePaper.Configuration N) :
    LinearGrowth U (fun t z => tailLog G t i z σ) :=
  ((hE σ).sub ((node_growth G hE i).const_mul _)).sub
    (LinearGrowth.sum fun j _ => (node_growth G hE j).const_mul _)

private theorem pathLog_growth {U : Set ℝ} (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    (σ : QuantitativePaper.Configuration N) :
    LinearGrowth U (fun t z => pathLog G t z σ) :=
  (hE σ).sub (LinearGrowth.sum fun j _ => (node_growth G hE j).const_mul _)

private theorem pastLog_suffixPath (t : ℝ) (i : Fin (K + 2)) (x y : Drivers J) :
    pastLog G t i (G.suffixPath i x y) = pastLog G t i x := by
  unfold pastLog
  rw [node_suffixPath G t le_rfl]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [node_suffixPath G t (Finset.mem_filter.mp hj).2.le]

private theorem split_label_sum (i : Fin (K + 2)) (a : Fin (K + 2) → ℝ) :
    ∑ j, a j = (∑ j ∈ Finset.univ.filter (fun j => j < i), a j) +
      a i + ∑ j ∈ Finset.univ.filter (fun j => i < j), a j := by
  classical
  have hs : Finset.univ.filter (fun j : Fin (K + 2) => ¬ j < i) =
      insert i (Finset.univ.filter (fun j => i < j)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, not_lt]
    rw [le_iff_eq_or_lt, eq_comm]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => j < i) a, hs,
    Finset.sum_insert (by simp : i ∉ Finset.univ.filter (fun j => i < j))]
  ring

private theorem pathLog_split (t : ℝ) (i : Fin (K + 2)) (z : Drivers J)
    (σ : QuantitativePaper.Configuration N) :
    pathLog G t z σ = tailLog G t i z σ + pastLog G t i z := by
  unfold pathLog tailLog pastLog
  rw [split_label_sum i]
  simp only [weight]
  ring

private theorem tailLog_step (t : ℝ) (i j : Fin (K + 2)) (hij : j.val = i.val + 1)
    (z : Drivers J) (σ : QuantitativePaper.Configuration N) :
    tailLog G t i z σ = tailLog G t j z σ +
      G.mass i.val * (G.node t j z - G.node t i z) := by
  classical
  have hs : Finset.univ.filter (fun k : Fin (K + 2) => i < k) =
      insert j (Finset.univ.filter (fun k => j < k)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.lt_def, Fin.ext_iff]
    omega
  have hw : G.weight j = G.mass j.val - G.mass i.val := by
    simp [weight, previousMass, hij]
  unfold tailLog
  rw [hs, Finset.sum_insert (by simp : j ∉ Finset.univ.filter (fun k => j < k)), hw]
  ring

private def tailIntegrand (f : Drivers J → QuantitativePaper.Configuration N → ℝ)
    (t : ℝ) (i : Fin (K + 2)) (z : Drivers J) : ℝ :=
  ∑ σ, f z σ * Real.exp (tailLog G t i z σ)

private def pathIntegrand (f : Drivers J → QuantitativePaper.Configuration N → ℝ)
    (t : ℝ) (z : Drivers J) : ℝ :=
  ∑ σ, f z σ * Real.exp (pathLog G t z σ)

private theorem prefix_eq_integral {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    {f : ℝ → Drivers J → QuantitativePaper.Configuration N → ℝ}
    (hf : ∀ σ, ExpGrowth U (fun t z => f t z σ)) {t : ℝ} (ht : t ∈ U)
    (i : Fin (K + 2)) (x : Drivers J) :
    G.prefixExpectation t i x (f t) =
      ∫ y, tailIntegrand G (f t) t i (G.suffixPath i x y) ∂γ J := by
  unfold prefixExpectation tailIntegrand
  rw [integral_finsetSum]
  · rfl
  · intro σ _
    exact (((hf σ).mul (tailLog_growth G hE i σ).exp).comp_splice
      (fun k => (G.block k).val < i.val) x).integrable ht

private theorem single_eq_integral {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    {f : ℝ → Drivers J → QuantitativePaper.Configuration N → ℝ}
    (hf : ∀ σ, ExpGrowth U (fun t z => f t z σ)) {t : ℝ} (ht : t ∈ U) :
    G.singleExpectation t (f t) = ∫ z, pathIntegrand G (f t) t z ∂γ J := by
  unfold singleExpectation pathIntegrand
  rw [integral_finsetSum]
  · rfl
  · intro σ _
    exact ((hf σ).mul (pathLog_growth G hE σ).exp).integrable ht

private theorem prefix_growth {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    {f : ℝ → Drivers J → QuantitativePaper.Configuration N → ℝ}
    (hf : ∀ σ, ExpGrowth U (fun t z => f t z σ)) (i : Fin (K + 2)) :
    ExpGrowth U (fun t x => G.prefixExpectation t i x (f t)) := by
  apply ExpGrowth.sum
  intro σ _
  exact ((hf σ).mul (tailLog_growth G hE i σ).exp).integral_splice
    (fun k => (G.block k).val < i.val)

private theorem prefix_suffixPath (t : ℝ) (i : Fin (K + 2)) (x y : Drivers J)
    (f : Drivers J → QuantitativePaper.Configuration N → ℝ) :
    G.prefixExpectation t i (G.suffixPath i x y) f = G.prefixExpectation t i x f := by
  have he (v : Drivers J) : G.suffixPath i (G.suffixPath i x y) v = G.suffixPath i x v := by
    ext k
    change (if (G.block k).val < i.val then
      (if (G.block k).val < i.val then x k else y k) else v k) =
      if (G.block k).val < i.val then x k else v k
    split_ifs <;> rfl
  simp only [prefixExpectation, he]

private theorem single_eq_prefix_zero (t : ℝ) (x : Drivers J)
    (f : Drivers J → QuantitativePaper.Configuration N → ℝ) :
    G.singleExpectation t f = G.prefixExpectation t 0 x f := by
  have hp (y : Drivers J) : G.suffixPath 0 x y = y := by
    ext k
    change (if (G.block k).val < 0 then x k else y k) = y k
    simp
  have hl (z σ) : pathLog G t z σ = tailLog G t 0 z σ := by
    rw [pathLog_split G t 0]
    simp [pastLog, previousMass]
  simp only [singleExpectation, prefixExpectation, hp]
  exact congrArg (fun logDensity : Drivers J → QuantitativePaper.Configuration N → ℝ =>
    ∑ σ, ∫ y, f y σ * Real.exp (logDensity y σ) ∂γ J) (funext fun z => funext (hl z))

private theorem prefix_terminal (t : ℝ) (i : Fin (K + 2)) (hi : i.val = K + 1)
    (x : Drivers J) (f : Drivers J → QuantitativePaper.Configuration N → ℝ) :
    G.prefixExpectation t i x f = ∑ σ, f x σ * Real.exp (G.energy t x σ - G.node t i x) := by
  have hp (y : Drivers J) : G.suffixPath i x y = x := by
    ext k
    change (if (G.block k).val < i.val then x k else y k) = x k
    simp [hi, (G.block k).isLt]
  have he : (Finset.univ.filter (fun j : Fin (K + 2) => i < j)) = ∅ := by
    ext j
    have hj := j.isLt
    simp [Fin.lt_def, hi, show ¬ K + 1 < j.val by omega]
  simp [prefixExpectation, hp, he, hi, G.spinMass]

private theorem prefix_step {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    {f : ℝ → Drivers J → QuantitativePaper.Configuration N → ℝ}
    (hf : ∀ σ, ExpGrowth U (fun t z => f t z σ)) {t : ℝ} (ht : t ∈ U)
    (i j : Fin (K + 2)) (hij : j.val = i.val + 1) (x : Drivers J) :
    G.prefixExpectation t i x (f t) =
      ∫ y, G.prefixExpectation t j (G.replaceBlock i.val x y) (f t) *
        Real.exp (G.mass i.val * (G.node t j (G.replaceBlock i.val x y) - G.node t i x)) ∂γ J := by
  have hg : ExpGrowth U (fun u z => tailIntegrand G (f u) u i z) :=
    ExpGrowth.sum fun σ _ => (hf σ).mul (tailLog_growth G hE i σ).exp
  rw [prefix_eq_integral G hE hf ht, suffix_integral_step G hg ht i j hij]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  dsimp only
  rw [prefix_eq_integral G hE hf ht, ← integral_mul_const]
  apply integral_congr_ae
  refine ae_of_all _ fun v => ?_
  dsimp only
  have hij' : i ≤ j := Fin.le_iff_val_le_val.mpr (by omega)
  have hn : G.node t i (G.replaceBlock i.val x y) = G.node t i x := by
    apply node_congr
    intro k hk
    change (if (G.block k).val = i.val then y k else x k) = x k
    simp [Nat.ne_of_lt hk]
  simp only [tailIntegrand, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  rw [tailLog_step G t i j hij, Real.exp_add, mul_assoc,
    node_suffixPath G t le_rfl, node_suffixPath G t hij', hn]

private def blockPartition (i j : Fin (K + 2)) (t : ℝ) (x : Drivers J) : ℝ :=
  ∫ y, Real.exp (G.mass i.val * G.node t j (G.replaceBlock i.val x y)) ∂γ J

private theorem blockPartition_growth {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    (i j : Fin (K + 2)) (x : Drivers J) :
    ExpGrowth U (fun t y => Real.exp (G.mass i.val * G.node t j (G.replaceBlock i.val x y))) := by
  simp only [replaceBlock_eq_splice]
  exact ((node_growth G hE j).const_mul (G.mass i.val)).exp.comp_splice
    (fun k => (G.block k).val ≠ i.val) x

private theorem blockPartition_pos {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ)) {t : ℝ} (ht : t ∈ U)
    (i j : Fin (K + 2)) (x : Drivers J) : 0 < blockPartition G i j t x :=
  integral_exp_pos ((blockPartition_growth G hE i j x).integrable ht)

private theorem exp_node_eq_blockPartition {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ)) {t : ℝ} (ht : t ∈ U)
    (i j : Fin (K + 2)) (hij : j.val = i.val + 1) (x : Drivers J) :
    Real.exp (G.mass i.val * G.node t i x) = blockPartition G i j t x := by
  rw [show G.node t i x = Real.log (blockPartition G i j t x) / G.mass i.val from
    node_step G t i j hij x]
  rw [mul_div_cancel₀ _ (mass_pos G i.val).ne', Real.exp_log (blockPartition_pos G hE ht i j x)]

private theorem prefix_one {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ)) {t : ℝ} (ht : t ∈ U)
    (i : Fin (K + 2)) (x : Drivers J) :
    G.prefixExpectation t i x (fun _ _ => 1) = 1 := by
  induction i using Fin.reverseInduction generalizing x with
  | last =>
    rw [prefix_terminal G t _ rfl, node_last G t _ rfl]
    have hp := QuantitativePaper.terminalPartition_pos (G.energy t x)
    change 0 < ∑ σ, Real.exp (G.energy t x σ) at hp
    simp_rw [one_mul, Real.exp_sub, Real.exp_log hp]
    rw [← Finset.sum_div, div_self hp.ne']
  | cast i ih =>
    rw [prefix_step G hE (f := fun _ _ _ => 1) (fun _ => ExpGrowth.const 1) ht
      i.castSucc i.succ rfl x]
    simp_rw [ih, one_mul, mul_sub, Real.exp_sub,
      exp_node_eq_blockPartition G hE ht i.castSucc i.succ rfl x]
    rw [integral_div]
    exact div_self (blockPartition_pos G hE ht i.castSucc i.succ x).ne'

private theorem hasDerivAt_node {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ Ioo G.left G.right)
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    (hA : ∀ σ, ExpGrowth U (fun t z => G.energyDerivative t z σ))
    (i : Fin (K + 2)) :
    ∀ t ∈ U, ∀ x, HasDerivAt (fun u => G.node u i x)
      (G.prefixExpectation t i x (G.energyDerivative t)) t := by
  induction i using Fin.reverseInduction with
  | last =>
    intro t ht x
    have hd : HasDerivAt (fun u => ∑ σ, Real.exp (G.energy u x σ))
        (∑ σ, Real.exp (G.energy t x σ) * G.energyDerivative t x σ) t :=
      HasDerivAt.fun_sum fun σ _ => (hasDerivAt_energy G (hUI ht) x σ).exp
    have hp := QuantitativePaper.terminalPartition_pos (G.energy t x)
    change 0 < ∑ σ, Real.exp (G.energy t x σ) at hp
    rw [prefix_terminal G t _ rfl]
    simp_rw [node_last G _ (Fin.last (K + 1)) rfl, Real.exp_sub, Real.exp_log hp, ← mul_div_assoc,
      mul_comm (G.energyDerivative t x _), ← Finset.sum_div]
    exact hd.log hp.ne'
  | cast i ih =>
    intro t ht x
    let m := G.mass i.val
    let next (u : ℝ) (y : Drivers J) := G.node u i.succ (G.replaceBlock i.val x y)
    let A (u : ℝ) (y : Drivers J) :=
      G.prefixExpectation u i.succ (G.replaceBlock i.val x y) (G.energyDerivative u)
    have hA' : ExpGrowth U A := by
      simpa only [A, replaceBlock_eq_splice] using
        (prefix_growth G hE hA i.succ).comp_splice (fun k => (G.block k).val ≠ i.val) x
    have hg : ExpGrowth U (fun u y => Real.exp (m * next u y)) :=
      blockPartition_growth G hE i.castSucc i.succ x
    have hd : HasDerivAt (fun u => blockPartition G i.castSucc i.succ u x)
        (∫ y, Real.exp (m * next t y) * (m * A t y) ∂γ J) t :=
      hg.hasDerivAt_integral (hg.mul ((ExpGrowth.const m).mul hA')) ht (hU.mem_nhds ht)
        (fun u hu y => ((ih u hu (G.replaceBlock i.val x y)).const_mul m).exp)
    have hp := blockPartition_pos G hE ht i.castSucc i.succ x
    have hlog := (hd.log hp.ne').div_const m
    rw [show (fun u => G.node u i.castSucc x) =
        (fun u => Real.log (blockPartition G i.castSucc i.succ u x) / m) from
      funext fun u => node_step G u i.castSucc i.succ rfl x]
    rw [prefix_step G hE hA ht i.castSucc i.succ rfl x]
    convert hlog using 1
    rw [← integral_div, ← integral_div]
    apply integral_congr_ae
    refine ae_of_all _ fun y => ?_
    change A t y * Real.exp (m * (next t y - G.node t i.castSucc x)) = _
    rw [mul_sub, Real.exp_sub, show Real.exp (m * G.node t i.castSucc x) =
        blockPartition G i.castSucc i.succ t x from
      exp_node_eq_blockPartition G hE ht i.castSucc i.succ rfl x]
    field_simp [show m ≠ 0 from (mass_pos G i.val).ne', hp.ne']

private theorem single_mul_prefix {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    {f : ℝ → Drivers J → QuantitativePaper.Configuration N → ℝ}
    (hf : ∀ σ, ExpGrowth U (fun t z => f t z σ))
    {g : ℝ → Drivers J → ℝ} (hg : ExpGrowth U g)
    {t : ℝ} (ht : t ∈ U) (i : Fin (K + 2))
    (hprefix : ∀ x y, g t (G.suffixPath i x y) = g t x) :
    G.singleExpectation t (fun z σ => g t z * f t z σ) =
      ∫ x, (g t x * Real.exp (pastLog G t i x)) * G.prefixExpectation t i x (f t) ∂γ J := by
  have hgf : ∀ σ, ExpGrowth U (fun u z => g u z * f u z σ) := fun σ => hg.mul (hf σ)
  have hF : ExpGrowth U (fun u z => pathIntegrand G (fun x σ => g u x * f u x σ) u z) :=
    ExpGrowth.sum fun σ _ => (hgf σ).mul (pathLog_growth G hE σ).exp
  rw [single_eq_integral G hE hgf ht]
  refine (integral_splice (hF.integrable ht) (fun k => (G.block k).val < i.val)).symm.trans ?_
  apply integral_congr_ae
  refine ae_of_all _ fun x => ?_
  dsimp only
  rw [prefix_eq_integral G hE hf ht, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun y => ?_
  change pathIntegrand G (fun z σ => g t z * f t z σ) t (G.suffixPath i x y) =
    _ * tailIntegrand G (f t) t i (G.suffixPath i x y)
  unfold pathIntegrand tailIntegrand
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  dsimp only
  rw [pathLog_split G t i, pastLog_suffixPath G t i, hprefix, Real.exp_add]
  ring

private theorem single_prefix_covariance {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    {f : ℝ → Drivers J → QuantitativePaper.Configuration N → ℝ}
    (hf : ∀ σ, ExpGrowth U (fun t z => f t z σ)) {t : ℝ} (ht : t ∈ U)
    (i : Fin (K + 2)) :
    let p := fun z => G.prefixExpectation t i z (f t)
    G.singleExpectation t (fun z σ => p z * f t z σ) =
      G.singleExpectation t (fun z _ => p z * p z) := by
  let p (u : ℝ) (z : Drivers J) := G.prefixExpectation u i z (f u)
  have hp : ExpGrowth U p := prefix_growth G hE hf i
  have hprefix (x y) : p t (G.suffixPath i x y) = p t x := prefix_suffixPath G t i x y (f t)
  change G.singleExpectation t (fun z σ => p t z * f t z σ) =
    G.singleExpectation t (fun z _ => p t z * p t z)
  rw [single_mul_prefix G hE hf hp ht i hprefix]
  rw [show (fun z (_ : QuantitativePaper.Configuration N) => p t z * p t z) =
      (fun z _ => (p t z * p t z) * 1) by funext z σ; rw [mul_one]]
  rw [single_mul_prefix G hE (f := fun _ _ _ => 1) (fun _ => ExpGrowth.const 1)
    (hp.mul hp) ht i (fun x y => by rw [hprefix x y])]
  simp_rw [prefix_one G hE ht i, mul_one]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by
    change (p t x * Real.exp (pastLog G t i x)) * p t x = _
    ring

private theorem single_add {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    {f g : ℝ → Drivers J → QuantitativePaper.Configuration N → ℝ}
    (hf : ∀ σ, ExpGrowth U (fun t z => f t z σ))
    (hg : ∀ σ, ExpGrowth U (fun t z => g t z σ)) {t : ℝ} (ht : t ∈ U) :
    G.singleExpectation t (fun z σ => f t z σ + g t z σ) =
      G.singleExpectation t (f t) + G.singleExpectation t (g t) := by
  change (∑ σ, ∫ z, (f t z σ + g t z σ) * Real.exp (pathLog G t z σ) ∂γ J) = _
  simp_rw [add_mul, integral_add
    (((hf _).mul (pathLog_growth G hE _).exp).integrable ht)
    (((hg _).mul (pathLog_growth G hE _).exp).integrable ht)]
  exact Finset.sum_add_distrib

private theorem single_sub {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    {f g : ℝ → Drivers J → QuantitativePaper.Configuration N → ℝ}
    (hf : ∀ σ, ExpGrowth U (fun t z => f t z σ))
    (hg : ∀ σ, ExpGrowth U (fun t z => g t z σ)) {t : ℝ} (ht : t ∈ U) :
    G.singleExpectation t (fun z σ => f t z σ - g t z σ) =
      G.singleExpectation t (f t) - G.singleExpectation t (g t) := by
  change (∑ σ, ∫ z, (f t z σ - g t z σ) * Real.exp (pathLog G t z σ) ∂γ J) = _
  simp_rw [sub_mul, integral_sub
    (((hf _).mul (pathLog_growth G hE _).exp).integrable ht)
    (((hg _).mul (pathLog_growth G hE _).exp).integrable ht)]
  exact Finset.sum_sub_distrib _ _

private theorem single_weighted_sum {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    {f : Fin (K + 2) → ℝ → Drivers J → QuantitativePaper.Configuration N → ℝ}
    (hf : ∀ i σ, ExpGrowth U (fun t z => f i t z σ)) {t : ℝ} (ht : t ∈ U) :
    G.singleExpectation t (fun z σ => ∑ i, G.weight i * f i t z σ) =
      ∑ i, G.weight i * G.singleExpectation t (f i t) := by
  have hs (σ : QuantitativePaper.Configuration N) :
      (∫ z, (∑ i, G.weight i * f i t z σ) * Real.exp (pathLog G t z σ) ∂γ J) =
        ∑ i, G.weight i * ∫ z, f i t z σ * Real.exp (pathLog G t z σ) ∂γ J := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul]
    · intro i _
      exact (((ExpGrowth.const (G.weight i)).mul
        ((hf i σ).mul (pathLog_growth G hE σ).exp)).integrable ht)
  change (∑ σ, ∫ z, (∑ i, G.weight i * f i t z σ) * Real.exp (pathLog G t z σ) ∂γ J) =
    ∑ i, G.weight i * ∑ σ, ∫ z, f i t z σ * Real.exp (pathLog G t z σ) ∂γ J
  simp_rw [hs, Finset.mul_sum]
  exact Finset.sum_comm

private theorem sum_weight : ∑ i : Fin (K + 2), G.weight i = 1 := by
  rw [Fin.sum_univ_succ]
  have he (i : Fin (K + 1)) : G.weight i.succ = G.mass (i.val + 1) - G.mass i.val := by
    simp [weight, previousMass]
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => G.mass (i + 1) - G.mass i),
    Finset.sum_range_sub]
  simp [weight, previousMass, G.spinMass]

private def pathScore (t : ℝ) (z : Drivers J) (σ : QuantitativePaper.Configuration N) : ℝ :=
  G.energyDerivative t z σ -
    ∑ i : Fin (K + 2), G.weight i * G.prefixExpectation t i z (G.energyDerivative t)

private theorem hasDerivAt_single_energyDerivative {U : Set ℝ} (hU : IsOpen U)
    (hUI : U ⊆ Ioo G.left G.right)
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    (hA : ∀ σ, ExpGrowth U (fun t z => G.energyDerivative t z σ))
    (hB : ∀ σ, ExpGrowth U (fun t z => G.energySecondDerivative t z σ))
    {t : ℝ} (ht : t ∈ U) :
    HasDerivAt (fun u => G.singleExpectation u (G.energyDerivative u))
      (G.singleExpectation t (fun z σ => G.energySecondDerivative t z σ +
        G.energyDerivative t z σ * pathScore G t z σ)) t := by
  apply HasDerivAt.fun_sum
  intro σ _
  have hD : ExpGrowth U (fun u z => pathScore G u z σ) :=
    (hA σ).sub (ExpGrowth.sum fun i _ =>
      (ExpGrowth.const (G.weight i)).mul (prefix_growth G hE hA i))
  have hg := (pathLog_growth G hE σ).exp
  refine ((hA σ).mul hg).hasDerivAt_integral
    (((hB σ).add ((hA σ).mul hD)).mul hg) ht (hU.mem_nhds ht) ?_
  intro u hu z
  have hp : HasDerivAt (fun v => pathLog G v z σ) (pathScore G u z σ) u :=
    (hasDerivAt_energy G (hUI hu) z σ).sub
      (HasDerivAt.fun_sum fun i _ =>
        (hasDerivAt_node G hU hUI hE hA i u hu z).const_mul (G.weight i))
  convert (hasDerivAt_energyDerivative G (hUI hu) z σ).mul hp.exp using 1
  ring

private theorem score_to_variances {U : Set ℝ}
    (hE : ∀ σ, LinearGrowth U (fun t z => G.energy t z σ))
    (hA : ∀ σ, ExpGrowth U (fun t z => G.energyDerivative t z σ))
    (hB : ∀ σ, ExpGrowth U (fun t z => G.energySecondDerivative t z σ))
    {t : ℝ} (ht : t ∈ U) :
    G.singleExpectation t (fun z σ => G.energySecondDerivative t z σ +
        G.energyDerivative t z σ * pathScore G t z σ) =
      G.singleExpectation t (G.energySecondDerivative t) +
        ∑ i : Fin (K + 2), G.weight i * G.singleExpectation t (fun z σ =>
          (G.energyDerivative t z σ - G.prefixExpectation t i z (G.energyDerivative t)) ^ 2) := by
  let A := G.energyDerivative
  let B := G.energySecondDerivative
  let p (i : Fin (K + 2)) (u : ℝ) (z : Drivers J) :=
    G.prefixExpectation u i z (G.energyDerivative u)
  let d (i : Fin (K + 2)) (u : ℝ) (z : Drivers J) (σ : QuantitativePaper.Configuration N) :=
    A u z σ - p i u z
  have hp (i) : ExpGrowth U (p i) := prefix_growth G hE hA i
  have hd (i σ) : ExpGrowth U (fun u z => d i u z σ) := (hA σ).sub (hp i)
  have hsum (z σ) : A t z σ * pathScore G t z σ =
      ∑ i, G.weight i * (A t z σ * d i t z σ) := by
    unfold pathScore
    have h : (∑ i : Fin (K + 2), G.weight i * (A t z σ * d i t z σ)) =
        A t z σ * (∑ i : Fin (K + 2), G.weight i * (A t z σ - p i t z)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      dsimp only [d]
      ring
    rw [h]
    congr 1
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_weight G, one_mul]
    rfl
  have hvar (i : Fin (K + 2)) : G.singleExpectation t (fun z σ => A t z σ * d i t z σ) =
      G.singleExpectation t (fun z σ => (d i t z σ) ^ 2) := by
    have he (z σ) : A t z σ * d i t z σ =
        (d i t z σ) ^ 2 + (p i t z * A t z σ - p i t z * p i t z) := by
      dsimp only [d]
      ring
    simp_rw [he]
    rw [single_add G hE (f := fun u z σ => (d i u z σ) ^ 2)
      (g := fun u z σ => p i u z * A u z σ - p i u z * p i u z)
      (fun σ => by simpa only [pow_two] using (hd i σ).mul (hd i σ))
      (fun σ => ((hp i).mul (hA σ)).sub ((hp i).mul (hp i))) ht,
      single_sub G hE (fun σ => (hp i).mul (hA σ)) (fun _ => (hp i).mul (hp i)) ht]
    rw [single_prefix_covariance G hE hA ht i, sub_self, add_zero]
  change G.singleExpectation t (fun z σ => B t z σ + A t z σ * pathScore G t z σ) = _
  simp_rw [hsum]
  have hterm (i σ) : ExpGrowth U (fun u z => A u z σ * d i u z σ) := (hA σ).mul (hd i σ)
  rw [single_add G hE hB (g := fun u z σ => ∑ i, G.weight i * (A u z σ * d i u z σ))
    (fun σ => ExpGrowth.sum fun i _ => (ExpGrowth.const (G.weight i)).mul (hterm i σ)) ht,
    single_weighted_sum G hE hterm ht]
  simp_rw [hvar]
  rfl

end SKUpper

public theorem SKUpper.affineVarianceConcavityLabelledGaussianDerivatives_of_deps :
    SKUpper.AffineVarianceConcavityLabelledGaussianDerivativesStatement := by
  intro N J K G θ hθ
  let a := (G.left + θ) / 2
  let b := (θ + G.right) / 2
  let U := Ioo a b
  let V := Icc a b
  have hU : IsOpen U := isOpen_Ioo
  have ha : G.left < a := by dsimp [a]; linarith [hθ.1]
  have hb : b < G.right := by dsimp [b]; linarith [hθ.2]
  have hθU : θ ∈ U := ⟨by dsimp [a]; linarith [hθ.1], by dsimp [b]; linarith [hθ.2]⟩
  have hUV : U ⊆ V := Ioo_subset_Icc_self
  have hVI : V ⊆ Ioo G.left G.right := fun _ ht => ⟨ha.trans_le ht.1, ht.2.trans_lt hb⟩
  have hgrowth (σ) := energy_growths G hUV isCompact_Icc hVI σ
  have hE (σ) := (hgrowth σ).1
  have hA (σ) := (hgrowth σ).2.1.toExp
  have hB (σ) := (hgrowth σ).2.2.toExp
  have hroot (t) (ht : t ∈ U) :
      HasDerivAt G.root (G.singleExpectation t (G.energyDerivative t)) t := by
    rw [single_eq_prefix_zero G t 0]
    exact hasDerivAt_node G hU (hUV.trans hVI) hE hA 0 t ht 0
  have hd := hasDerivAt_single_energyDerivative G hU (hUV.trans hVI) hE hA hB hθU
  have hd' := hd.congr_of_eventuallyEq
    (show deriv G.root =ᶠ[𝓝 θ] (fun t => G.singleExpectation t (G.energyDerivative t)) from by
      filter_upwards [hU.mem_nhds hθU] with t ht
      exact (hroot t ht).deriv)
  exact ⟨(hroot θ hθU).differentiableAt, hd'.differentiableAt,
    hd'.deriv.trans (score_to_variances G hE hA hB hθU)⟩
