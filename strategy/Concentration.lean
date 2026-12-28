module
public import TwoCopy
public import Targets.CoupledLipschitz
public import Lemmas.SpinGlass.gaussian_concentration

@[expose] public section

open MeasureTheory ProbabilityTheory Set SpinGlass SpinGlass.Targets
open scoped BigOperators InnerProductSpace NNReal

namespace SKSharp.TwoCopy
noncomputable section

private abbrev DisorderSpace (n : ℕ) := EuclideanSpace ℝ (SKMeanBias.Edge n)

private theorem ofLp_measurable (n : ℕ) :
    Measurable (WithLp.ofLp : DisorderSpace n → SKMeanBias.Couplings n) := by
  fun_prop

private theorem euclidean_map (n : ℕ) :
    (SYK.standardGaussianMeasureOnEuclidean (SKMeanBias.Edge n)).map
      (WithLp.ofLp : DisorderSpace n → SKMeanBias.Couplings n) =
        SKMeanBias.couplingLaw n := by
  rw [SYK.standardGaussianMeasureOnEuclidean,
    Measure.map_map (ofLp_measurable n) (by fun_prop)]
  simp [SKMeanBias.couplingLaw, Function.comp_def]

private def coefficient (n : ℕ) (β : ℝ) (σ : Config n) : DisorderSpace n :=
  WithLp.toLp 2 fun e : SKMeanBias.Edge n => β / Real.sqrt (n:ℝ) *
    SKMeanBias.spinSign (σ e.val.1) * SKMeanBias.spinSign (σ e.val.2)

private theorem energy_eq_inner {n : ℕ} (β : ℝ) (σ : Config n) (z : DisorderSpace n) :
    SKMeanBias.hamiltonian β z.ofLp σ = inner ℝ (coefficient n β σ) z := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, SKMeanBias.hamiltonian, Finset.mul_sum]
  simp only [star_trivial, coefficient]
  apply Finset.sum_congr rfl
  intro e _
  ring

private def energyLip (n : ℕ) (β : ℝ) : ℝ :=
  (1 + |β|) * Real.sqrt (n:ℝ)

private theorem energyLip_pos {n : ℕ} (hn : 0 < n) (β : ℝ) :
    0 < energyLip n β := by
  exact mul_pos (by positivity) (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))

private theorem coefficient_norm_le {n : ℕ} (hn : 0 < n) (β : ℝ) (σ : Config n) :
    ‖coefficient n β σ‖ ≤ energyLip n β := by
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hc : (Fintype.card (SKMeanBias.Edge n):ℝ) ≤ (n:ℝ)^2 := by
    have h := Fintype.card_le_of_injective
      (fun e : SKMeanBias.Edge n => e.val) Subtype.val_injective
    rw [Fintype.card_prod, Fintype.card_fin, ← pow_two] at h
    exact_mod_cast h
  have hs (b : Bool) : SKMeanBias.spinSign b ^ 2 = 1 := by
    cases b <;> simp [SKMeanBias.spinSign]
  have hsq : ‖coefficient n β σ‖^2 = (Fintype.card (SKMeanBias.Edge n):ℝ) *
      (β^2/(n:ℝ)) := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [coefficient, mul_pow, hs, div_pow, Real.sq_sqrt hn0.le, nsmul_eq_mul]
  have hB : ‖coefficient n β σ‖^2 ≤ (n:ℝ)*β^2 := by
    rw [hsq]
    exact (mul_le_mul_of_nonneg_right hc (div_nonneg (sq_nonneg _) hn0.le)).trans_eq
      (by field_simp)
  have hLip : (energyLip n β)^2 = (n:ℝ)*(1+|β|)^2 := by
    rw [energyLip,mul_pow,Real.sq_sqrt hn0.le,mul_comm]
  rw [← sq_abs β] at hB
  apply le_of_pow_le_pow_left₀ (n := 2) (by decide) (energyLip_pos hn β).le
  rw [hLip]
  exact hB.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg β) (by linarith) _) hn0.le)

private theorem energy_abs_sub_le {n : ℕ} (hn : 0 < n) (β : ℝ) (σ : Config n)
    (z w : DisorderSpace n) :
    |SKMeanBias.hamiltonian β z.ofLp σ - SKMeanBias.hamiltonian β w.ofLp σ| ≤
      energyLip n β * ‖z-w‖ := by
  rw [energy_eq_inner,energy_eq_inner,← inner_sub_right]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (coefficient_norm_le hn β σ) (norm_nonneg _))

private theorem oneCopy_abs_sub_le {n : ℕ} (hn : 0 < n) (β : ℝ) (z w : DisorderSpace n) :
    |SKMeanBias.logPartition n β z.ofLp - SKMeanBias.logPartition n β w.ofLp| ≤
      energyLip n β * ‖z-w‖ := by
  exact abs_log_sum_exp_sub_le (fun σ => energy_abs_sub_le hn β σ z w)

private theorem twoCopy_abs_sub_le {n : ℕ} (hn : 0 < n) (β u : ℝ)
    (hatt : ∃ σ τ : Config n, overlap n σ τ = u) (z w : DisorderSpace n) :
    |Real.log (partition β z.ofLp u) - Real.log (partition β w.ofLp u)| ≤
      2 * energyLip n β * ‖z-w‖ := by
  classical
  let S := Finset.univ.filter (fun p : Config n × Config n => overlap n p.1 p.2 = u)
  have hS : S.Nonempty := by
    obtain ⟨σ,τ,hστ⟩ := hatt
    exact ⟨(σ,τ),by simp [S,hστ]⟩
  have hpart (g : SKMeanBias.Couplings n) : partition β g u =
      ∑ p ∈ S, Real.exp (SKMeanBias.hamiltonian β g p.1 + SKMeanBias.hamiltonian β g p.2) := by
    simp only [S,Finset.sum_filter,Fintype.sum_prod_type,partition]
  rw [hpart,hpart]
  apply abs_log_sum_exp_sub_le_on S hS
  intro p _
  have hσ := energy_abs_sub_le hn β p.1 z w
  have hτ := energy_abs_sub_le hn β p.2 z w
  rw [show _ + _ - (_ + _) =
      (SKMeanBias.hamiltonian β z.ofLp p.1 - SKMeanBias.hamiltonian β w.ofLp p.1) +
      (SKMeanBias.hamiltonian β z.ofLp p.2 - SKMeanBias.hamiltonian β w.ofLp p.2) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hσ,hτ])

private theorem oneCopy_lipschitz {n : ℕ} (hn : 0 < n) (β : ℝ) :
    LipschitzWith (energyLip n β).toNNReal
      (fun z : DisorderSpace n => SKMeanBias.logPartition n β z.ofLp) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ (energyLip_pos hn β).le]
  exact oneCopy_abs_sub_le hn β z w

private theorem twoCopy_lipschitz {n : ℕ} (hn : 0 < n) (β u : ℝ)
    (hatt : ∃ σ τ : Config n, overlap n σ τ = u) :
    LipschitzWith (2 * energyLip n β).toNNReal
      (fun z : DisorderSpace n => Real.log (partition β z.ofLp u)) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ (by positivity [energyLip_pos hn β])]
  exact twoCopy_abs_sub_le hn β u hatt z w

def logRatio {n : ℕ} (β u : ℝ) (g : SKMeanBias.Couplings n) : ℝ :=
  Real.log (partition β g u) - 2 * SKMeanBias.logPartition n β g

private theorem ratio_lipschitz {n : ℕ} (hn : 0 < n) (β u : ℝ)
    (hatt : ∃ σ τ : Config n, overlap n σ τ = u) :
    LipschitzWith (4 * energyLip n β).toNNReal
      (fun z : DisorderSpace n => logRatio β u z.ofLp) := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [Real.dist_eq,dist_eq_norm,Real.coe_toNNReal _ (by positivity [energyLip_pos hn β])]
  unfold logRatio
  let a := Real.log (partition β z.ofLp u) - Real.log (partition β w.ofLp u)
  let b := SKMeanBias.logPartition n β z.ofLp - SKMeanBias.logPartition n β w.ofLp
  have he : Real.log (partition β z.ofLp u) - 2*SKMeanBias.logPartition n β z.ofLp -
      (Real.log (partition β w.ofLp u) - 2*SKMeanBias.logPartition n β w.ofLp) = a + -(2*b) := by
    unfold a b
    ring
  rw [he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  have h₁ : |a| ≤ 2 * energyLip n β * ‖z-w‖ := twoCopy_abs_sub_le hn β u hatt z w
  have h₂ : |b| ≤ energyLip n β * ‖z-w‖ := oneCopy_abs_sub_le hn β z w
  linarith only [h₁,h₂]

private theorem integrable_gaussian_lipschitz {n : ℕ} (F : DisorderSpace n → ℝ)
    (L : ℝ) (hL : 0 < L) (hLip : LipschitzWith L.toNNReal F) :
    Integrable F (SYK.standardGaussianMeasureOnEuclidean (SKMeanBias.Edge n)) := by
  have h := (SYK.product_standardGaussian_hasSubgaussianMGF F L hL hLip).integrable
  simpa only [Pi.add_def, sub_add_cancel] using h.add (integrable_const
    (∫ z, F z ∂SYK.standardGaussianMeasureOnEuclidean (SKMeanBias.Edge n)))

private theorem oneCopy_measurable (n : ℕ) (β : ℝ) :
    Measurable (SKMeanBias.logPartition n β) := by
  unfold SKMeanBias.logPartition SKMeanBias.partitionFunction
  apply Measurable.log
  apply Finset.measurable_sum
  intro σ _
  unfold SKMeanBias.hamiltonian
  fun_prop

private theorem twoCopy_measurable (n : ℕ) (β u : ℝ) :
    Measurable (fun g : SKMeanBias.Couplings n => Real.log (partition β g u)) := by
  unfold partition
  apply Measurable.log
  apply Finset.measurable_sum
  intro σ _
  apply Finset.measurable_sum
  intro τ _
  by_cases hστ : overlap n σ τ = u
  · simp only [ite_eq_left hστ]
    unfold SKMeanBias.hamiltonian
    fun_prop
  · simp only [ite_eq_right hστ]
    exact measurable_const

theorem logRatio_measurable (n : ℕ) (β u : ℝ) :
    Measurable (logRatio (n := n) β u) :=
  (twoCopy_measurable n β u).sub (measurable_const.mul (oneCopy_measurable n β))

private theorem logRatio_mean {n : ℕ} (hn : 0 < n) (β u : ℝ)
    (hatt : ∃ σ τ : Config n, overlap n σ τ = u) :
    ∫ g, logRatio β u g ∂SKMeanBias.couplingLaw n =
      (n:ℝ) * (pressure n β u - 2 * SKMeanBias.pressure n β) := by
  let P := SYK.standardGaussianMeasureOnEuclidean (SKMeanBias.Edge n)
  have hmap := euclidean_map n
  have h1 : Integrable (SKMeanBias.logPartition n β) (SKMeanBias.couplingLaw n) := by
    rw [← hmap]
    apply (integrable_map_measure (oneCopy_measurable n β).aestronglyMeasurable
      (ofLp_measurable n).aemeasurable).mpr
    exact integrable_gaussian_lipschitz _ _ (energyLip_pos hn β) (oneCopy_lipschitz hn β)
  have h2 : Integrable (fun g => Real.log (partition β g u)) (SKMeanBias.couplingLaw n) := by
    rw [← hmap]
    apply (integrable_map_measure (twoCopy_measurable n β u).aestronglyMeasurable
      (ofLp_measurable n).aemeasurable).mpr
    exact integrable_gaussian_lipschitz _ _ (mul_pos (by norm_num) (energyLip_pos hn β))
      (twoCopy_lipschitz hn β u hatt)
  unfold logRatio
  rw [integral_sub h2 (h1.const_mul 2),integral_const_mul]
  unfold pressure SKMeanBias.pressure SKMeanBias.expectedLogPartition
  have hn0 : (n:ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  field_simp

theorem ratio_concentration {n : ℕ} (hn : 0 < n) (β u : ℝ)
    (hatt : ∃ σ τ : Config n, overlap n σ τ = u) {t : ℝ} (ht : 0 < t) :
    (SKMeanBias.couplingLaw n).real {g |
      (n:ℝ) * (pressure n β u - 2 * SKMeanBias.pressure n β + t) ≤
        Real.log (partition β g u) - 2 * SKMeanBias.logPartition n β g} ≤
      Real.exp (-((n:ℝ)*t^2)/(64*(1+|β|)^2)) := by
  let P := SYK.standardGaussianMeasureOnEuclidean (SKMeanBias.Edge n)
  let F := fun z : DisorderSpace n => logRatio β u z.ofLp
  let m := ∫ z, F z ∂P
  let E : Set (SKMeanBias.Couplings n) := {g |
    (n:ℝ) * (pressure n β u - 2 * SKMeanBias.pressure n β + t) ≤ logRatio β u g}
  have hBorel : MeasurableSet E := measurableSet_le measurable_const (logRatio_measurable n β u)
  have hm : m = (n:ℝ) * (pressure n β u - 2 * SKMeanBias.pressure n β) := by
    unfold m F
    rw [← integral_map (ofLp_measurable n).aemeasurable
      (logRatio_measurable n β u).aestronglyMeasurable]
    rw [euclidean_map n]
    exact logRatio_mean hn β u hatt
  have hE : (WithLp.ofLp : DisorderSpace n → SKMeanBias.Couplings n) ⁻¹' E =
      {z | (n:ℝ)*t ≤ F z - m} := by
    ext z
    change (n:ℝ) * (pressure n β u - 2 * SKMeanBias.pressure n β + t) ≤ F z ↔ _
    rw [mem_ofPred_eq,hm,mul_add]
    exact le_sub_iff_add_le'.symm
  have hC := (SYK.product_standardGaussian_hasSubgaussianMGF F (4*energyLip n β)
    (mul_pos (by norm_num) (energyLip_pos hn β)) (ratio_lipschitz hn β u hatt)).measure_ge_le
    (ε := (n:ℝ)*t) (by positivity)
  rw [Real.coe_toNNReal _ (sq_nonneg _)] at hC
  have hn0 : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have he : -((n:ℝ)*t)^2 / (2*(4*energyLip n β)^2) =
      -((n:ℝ)*t^2)/(32*(1+|β|)^2) := by
    simp only [energyLip,mul_pow,Real.sq_sqrt hn0.le]
    have hb : 1 + |β| ≠ 0 := by positivity
    field_simp
    ring
  change ((SKMeanBias.couplingLaw n).real E) ≤ _
  rw [measureReal_def, ← euclidean_map n, Measure.map_apply (ofLp_measurable n) hBorel,
    hE, ← measureReal_def]
  change P.real {z | (n:ℝ)*t ≤ F z - m} ≤ _
  refine hC.trans ?_
  rw [he]
  apply Real.exp_le_exp.mpr
  have hle : 32 * (1+|β|)^2 ≤ 64 * (1+|β|)^2 :=
    mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
  rw [neg_div,neg_div,neg_le_neg_iff]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hle

end
end SKSharp.TwoCopy
