module
public import SKUpper.Statements.I.AffineVarianceConcavityParts
import Lemmas.SpinGlass.gaussian_concentration
import Mathlib.Analysis.Calculus.ParametricIntegral

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators Topology NNReal

namespace SKUpper
open GaussianVarianceGrid

private abbrev γ (J : ℕ) : Measure (Drivers J) := stdGaussian (Drivers J)
private abbrev Spins (N : ℕ) := QuantitativePaper.Configuration N

private theorem gaussian_eq {J : ℕ} : SYK.standardGaussianMeasureOnEuclidean (Fin J) = γ J :=
  map_pi_eq_stdGaussian

private theorem integrable_exp_norm {J : ℕ} (c : ℝ) :
    Integrable (fun z : Drivers J => Real.exp (c * ‖z‖)) (γ J) := by
  rw [← gaussian_eq]
  exact SYK.integrable_exp_mul_norm c

private structure ExpControlled {X E : Type*} [NormedAddCommGroup X] [NormedAddCommGroup E]
    (f : X → E) : Prop where
  continuous : Continuous f
  bound : ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ x, ‖f x‖ ≤ C * Real.exp (c * ‖x‖)

namespace ExpControlled

variable {X E : Type*} [NormedAddCommGroup X] [NormedAddCommGroup E]

private theorem of_bounded {f : X → E} (hf : Continuous f) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x, ‖f x‖ ≤ C) : ExpControlled f :=
  ⟨hf, C, 0, hC, le_rfl, by simpa using hb⟩

private theorem const (a : E) : ExpControlled (fun _ : X => a) :=
  of_bounded continuous_const (norm_nonneg a) fun _ => le_rfl

private theorem add {f g : X → E} (hf : ExpControlled f) (hg : ExpControlled g) :
    ExpControlled (fun x => f x + g x) := by
  obtain ⟨A, a, hA, ha, hfa⟩ := hf.bound
  obtain ⟨B, b, hB, hb, hgb⟩ := hg.bound
  refine ⟨hf.continuous.add hg.continuous, A + B, max a b, by positivity,
    ha.trans (le_max_left _ _), fun x => ?_⟩
  rw [add_mul]
  refine (norm_add_le _ _).trans (add_le_add ((hfa x).trans ?_) ((hgb x).trans ?_))
  · gcongr
    exact le_max_left _ _
  · gcongr
    exact le_max_right _ _

private theorem sum {ι : Type*} (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, ExpControlled (f i)) : ExpControlled (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (const (X := X) (0 : E))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self _ _)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

private theorem smul [NormedSpace ℝ E] {f : X → ℝ} {g : X → E}
    (hf : ExpControlled f) (hg : ExpControlled g) : ExpControlled (fun x => f x • g x) := by
  obtain ⟨A, a, hA, ha, hfa⟩ := hf.bound
  obtain ⟨B, b, hB, hb, hgb⟩ := hg.bound
  refine ⟨hf.continuous.smul hg.continuous, A * B, a + b, by positivity, by positivity,
    fun x => ?_⟩
  rw [norm_smul, add_mul, Real.exp_add, mul_mul_mul_comm]
  exact mul_le_mul (hfa x) (hgb x) (norm_nonneg _) (by positivity)

private theorem mul {f g : X → ℝ} (hf : ExpControlled f) (hg : ExpControlled g) :
    ExpControlled (fun x => f x * g x) := hf.smul hg

private theorem postcomp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ E] [NormedSpace ℝ F]
    {f : X → E} (hf : ExpControlled f) (L : E →L[ℝ] F) :
    ExpControlled (fun x => L (f x)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := hf.bound
  refine ⟨L.continuous.comp hf.continuous, ‖L‖ * C, c, by positivity, hc, fun x => ?_⟩
  rw [mul_assoc]
  exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hb x) (norm_nonneg _))

private theorem integrable {J : ℕ} {f : Drivers J → E} (hf : ExpControlled f) :
    Integrable f (γ J) := by
  obtain ⟨C, c, _, _, h⟩ := hf.bound
  exact ((integrable_exp_norm c).const_mul C).mono' hf.continuous.aestronglyMeasurable
    (.of_forall h)

private theorem exp_of_lipschitz {f : X → ℝ} {C : ℝ≥0} (hf : LipschitzWith C f) :
    ExpControlled (fun x => Real.exp (f x)) := by
  refine ⟨Real.continuous_exp.comp hf.continuous, Real.exp (f 0), C, (Real.exp_pos _).le, C.coe_nonneg, fun x => ?_⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := hf.norm_sub_le x 0
  rw [sub_zero, Real.norm_eq_abs] at h
  linarith [le_abs_self (f x - f 0)]

end ExpControlled

section GaussianAverages

variable {J : ℕ}

private def coordinate (k : Fin J) : Drivers J →L[ℝ] ℝ := EuclideanSpace.proj k

private def mask (p : Fin J → Prop) [DecidablePred p] : Drivers J →L[ℝ] Drivers J :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin J => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun k => if p k then coordinate k else 0)

@[simp] private theorem mask_apply (p : Fin J → Prop) [DecidablePred p]
    (x : Drivers J) (k : Fin J) : mask p x k = if p k then x k else 0 := by
  change (if p k then coordinate k else 0) x = _
  split_ifs <;> rfl

private theorem norm_mask_le (p : Fin J → Prop) [DecidablePred p] (x : Drivers J) :
    ‖mask p x‖ ≤ ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [EuclideanSpace.real_norm_sq_eq, mask_apply]
  exact Finset.sum_le_sum fun k _ => by split_ifs <;> simp [sq_nonneg]

private def merge (p : Fin J → Prop) [DecidablePred p] (x y : Drivers J) : Drivers J :=
  mask p x + mask (fun k => ¬p k) y

@[simp] private theorem merge_apply (p : Fin J → Prop) [DecidablePred p]
    (x y : Drivers J) (k : Fin J) : merge p x y k = if p k then x k else y k := by
  change mask p x k + mask (fun k => ¬p k) y k = _
  by_cases h : p k <;> simp [h]

private theorem norm_merge_le (p : Fin J → Prop) [DecidablePred p] (x y : Drivers J) :
    ‖merge p x y‖ ≤ ‖x‖ + ‖y‖ :=
  (norm_add_le _ _).trans (add_le_add (norm_mask_le _ _) (norm_mask_le _ _))

@[fun_prop] private theorem continuous_merge (p : Fin J → Prop) [DecidablePred p] :
    Continuous (fun xy : Drivers J × Drivers J => merge p xy.1 xy.2) := by
  unfold merge
  fun_prop

private theorem hasFDerivAt_merge (p : Fin J → Prop) [DecidablePred p] (x y : Drivers J) :
    HasFDerivAt (fun z => merge p z y) (mask p) x := by
  have h := ((mask p).hasFDerivAt (x := x)).add (hasFDerivAt_const (mask (fun k => ¬p k) y) x)
  rw [add_zero] at h
  exact h

private theorem gaussian_merge (p : Fin J → Prop) [DecidablePred p] :
    MeasurePreserving (fun xy : Drivers J × Drivers J => merge p xy.1 xy.2)
      ((γ J).prod (γ J)) (γ J) := by
  let μ := gaussianReal 0 1
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin J => ℝ)).symm.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e (Measure.pi fun _ : Fin J => μ) (γ J) :=
    ⟨e.measurable, map_pi_eq_stdGaussian⟩
  let ep := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin J)
  have hp : MeasurePreserving ep (Measure.pi fun _ : Fin J => μ.prod μ)
      ((Measure.pi fun _ : Fin J => μ).prod (Measure.pi fun _ : Fin J => μ)) :=
    measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin J) (fun _ => μ) (fun _ => μ)
  have hcoord (k : Fin J) : MeasurePreserving (fun z : ℝ × ℝ => if p k then z.1 else z.2)
      (μ.prod μ) μ := by
    by_cases hk : p k
    · simpa only [hk, ite_true] using (measurePreserving_fst (μ := μ) (ν := μ))
    · simpa only [hk, ite_false] using (measurePreserving_snd (μ := μ) (ν := μ))
  have h := he.comp ((measurePreserving_pi _ _ hcoord).comp
    ((hp.symm ep).comp ((he.symm e).prod (he.symm e))))
  convert h using 1
  funext xy
  ext k
  rw [merge_apply]
  by_cases hk : p k <;> simp [e, ep, hk, Function.comp_def,
    MeasurableEquiv.arrowProdEquivProdArrow]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

private def average (p : Fin J → Prop) [DecidablePred p]
    (f : Drivers J → E) (x : Drivers J) : E :=
  ∫ y, f (merge p x y) ∂γ J

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem ExpControlled.slice {f : Drivers J → E} (hf : ExpControlled f)
    (p : Fin J → Prop) [DecidablePred p] (x : Drivers J) :
    ExpControlled (fun y => f (merge p x y)) := by
  obtain ⟨C, c, hC, hc, hb⟩ := hf.bound
  refine ⟨hf.continuous.comp (by fun_prop), C * Real.exp (c * ‖x‖), c,
    by positivity, hc, fun y => ?_⟩
  refine (hb _).trans ?_
  rw [mul_assoc, ← Real.exp_add, ← mul_add]
  gcongr
  exact norm_merge_le _ _ _

omit [CompleteSpace E] in
private theorem ExpControlled.average {f : Drivers J → E} (hf : ExpControlled f)
    (p : Fin J → Prop) [DecidablePred p] : ExpControlled (average p f) := by
  obtain ⟨C, c, hC, hc, hb⟩ := hf.bound
  have hle (x y : Drivers J) :
      ‖f (merge p x y)‖ ≤ (C * Real.exp (c * ‖x‖)) * Real.exp (c * ‖y‖) := by
    refine (hb _).trans ?_
    rw [mul_assoc, ← Real.exp_add, ← mul_add]
    gcongr
    exact norm_merge_le _ _ _
  have hi := integrable_exp_norm (J := J) c
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_,
    C * (∫ y : Drivers J, Real.exp (c * ‖y‖) ∂γ J), c,
    mul_nonneg hC (integral_nonneg fun _ => (Real.exp_pos _).le), hc, fun x => ?_⟩
  · apply continuousAt_of_dominated (bound := fun y =>
        (C * Real.exp (c * (‖x‖ + 1))) * Real.exp (c * ‖y‖))
    · exact .of_forall fun z => (hf.slice p z).continuous.aestronglyMeasurable
    · refine Filter.Eventually.mono (Metric.ball_mem_nhds x one_pos) fun z hz => .of_forall fun y => (hle z y).trans ?_
      have hz' : ‖z‖ ≤ ‖x‖ + 1 := by
        have hdist : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        linarith [norm_sub_norm_le z x]
      gcongr
    · exact hi.const_mul _
    · exact .of_forall fun y => (hf.continuous.comp (by fun_prop : Continuous fun z => merge p z y)).continuousAt
  · refine (norm_integral_le_integral_norm _).trans ?_
    calc
      _ ≤ ∫ y, (C * Real.exp (c * ‖x‖)) * Real.exp (c * ‖y‖) ∂γ J :=
        integral_mono_of_nonneg (.of_forall fun _ => norm_nonneg _) (hi.const_mul _)
          (.of_forall (hle x))
      _ = _ := by rw [integral_const_mul]; ring

omit [CompleteSpace E] in
private theorem integral_merge {f : Drivers J → E} (hf : ExpControlled f)
    (p : Fin J → Prop) [DecidablePred p] :
    (∫ x, average p f x ∂γ J) = ∫ x, f x ∂γ J := by
  have hm := gaussian_merge p
  have hi := hm.integrable_comp_of_integrable hf.integrable
  change (∫ x, ∫ y, f (merge p x y) ∂γ J ∂γ J) = _
  refine (integral_prod _ hi).symm.trans ?_
  conv_rhs => rw [← hm.map_eq]
  exact (integral_map hm.measurable.aemeasurable hf.continuous.aestronglyMeasurable).symm

omit [CompleteSpace E] in

private theorem average_average {f : Drivers J → E} (hf : ExpControlled f)
    (p q : Fin J → Prop) [DecidablePred p] [DecidablePred q] (hpq : ∀ k, p k → q k)
    (x : Drivers J) : average p (average q f) x = average p f x := by
  have h (y z : Drivers J) : merge q (merge p x y) z = merge p x (merge q y z) := by
    ext k
    by_cases hp : p k
    · simp [hp, hpq k hp]
    · by_cases hq : q k <;> simp [hp, hq]
  unfold average
  simp_rw [h]
  exact integral_merge (hf.slice p x) q

omit [CompleteSpace E] in
private theorem average_sum {ι : Type*} (s : Finset ι)
    (f : ι → Drivers J → E) (hf : ∀ i ∈ s, ExpControlled (f i))
    (p : Fin J → Prop) [DecidablePred p] (x : Drivers J) :
    average p (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, average p (f i) x :=
  integral_finsetSum _ (fun i hi => ((hf i hi).slice p x).integrable)

omit [CompleteSpace E] in
private theorem average_smul_prefix (p : Fin J → Prop) [DecidablePred p]
    {g : Drivers J → ℝ} (hg : ∀ x y, g (merge p x y) = g x) (f : Drivers J → E)
    (x : Drivers J) : average p (fun y => g y • f y) x = g x • average p f x := by
  unfold average
  simp_rw [hg, integral_smul]

private theorem average_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {f : Drivers J → E} (hf : ExpControlled f) (L : E →L[ℝ] F)
    (p : Fin J → Prop) [DecidablePred p] (x : Drivers J) :
    L (average p f x) = average p (fun y => L (f y)) x :=
  (L.integral_comp_comm (hf.slice p x).integrable).symm

end GaussianAverages

section LipschitzBounds

variable {J : ℕ}

private theorem average_exp_pos {F : Drivers J → ℝ}
    (hF : ExpControlled (fun z => Real.exp (F z)))
    (p : Fin J → Prop) [DecidablePred p] (x : Drivers J) :
    0 < average p (fun z => Real.exp (F z)) x :=
  integral_exp_pos (hF.slice p x).integrable

private theorem log_average_lipschitz (p : Fin J → Prop) [DecidablePred p]
    {F : Drivers J → ℝ} {C : ℝ≥0} (hF : LipschitzWith C F)
    (m : ℝ) (hm : 0 < m) :
    LipschitzWith C (fun x => Real.log (average p (fun y => Real.exp (m * F y)) x) / m) := by
  have he : ExpControlled (fun y => Real.exp (m * F y)) :=
    ExpControlled.exp_of_lipschitz ((lipschitzWith_smul m).comp hF)
  apply LipschitzWith.of_le_add_mul
  intro x z
  let a := (C : ℝ) * dist x z
  have hcomp (y : Drivers J) : F (merge p x y) ≤ F (merge p z y) + a := by
    refine (hF.le_add_mul (merge p x y) (merge p z y)).trans ?_
    gcongr
    simp only [dist_eq_norm, merge, add_sub_add_right_eq_sub, ← map_sub]
    simpa only [a, dist_eq_norm] using mul_le_mul_of_nonneg_left (norm_mask_le p (x - z)) C.coe_nonneg
  have hZ : average p (fun y => Real.exp (m * F y)) x ≤
      Real.exp (m * a) * average p (fun y => Real.exp (m * F y)) z := by
    unfold average
    rw [← integral_const_mul]
    apply integral_mono (he.slice p x).integrable ((he.slice p z).integrable.const_mul _)
    intro y
    change Real.exp (m * F (merge p x y)) ≤ Real.exp (m * a) * Real.exp (m * F (merge p z y))
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith [mul_le_mul_of_nonneg_left (hcomp y) hm.le]
  have hlog := Real.log_le_log (average_exp_pos he p x) hZ
  rw [Real.log_mul (Real.exp_ne_zero _) (average_exp_pos he p z).ne', Real.log_exp] at hlog
  exact (div_le_iff₀ hm).2 (by
    rw [add_mul, div_mul_cancel₀ _ hm.ne']
    linarith)

private def LipschitzBound {X : Type*} [PseudoMetricSpace X] (f : X → ℝ) : Prop :=
  ∃ C : ℝ≥0, LipschitzWith C f

namespace LipschitzBound

variable {X : Type*} [PseudoMetricSpace X]

private theorem const_mul {f : X → ℝ} (hf : LipschitzBound f) (a : ℝ) :
    LipschitzBound (fun x => a * f x) := by
  obtain ⟨C, hC⟩ := hf
  exact ⟨‖a‖₊ * C, (lipschitzWith_smul a).comp hC⟩

private theorem sub {f g : X → ℝ} (hf : LipschitzBound f) (hg : LipschitzBound g) :
    LipschitzBound (fun x => f x - g x) := by
  obtain ⟨C, hC⟩ := hf
  obtain ⟨D, hD⟩ := hg
  exact ⟨C + D, hC.sub hD⟩

private theorem sum {ι : Type*} (s : Finset ι) (f : ι → X → ℝ)
    (hf : ∀ i ∈ s, LipschitzBound (f i)) :
    LipschitzBound (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (show LipschitzBound (fun _ : X => 0) from ⟨0, LipschitzWith.const _⟩)
  | insert i s hi ih =>
    obtain ⟨A, ha⟩ := hf i (Finset.mem_insert_self _ _)
    obtain ⟨B, hb⟩ := ih fun j hj => hf j (Finset.mem_insert_of_mem hj)
    exact ⟨A + B, by simpa only [Finset.sum_insert hi] using ha.add hb⟩

private theorem exp {X : Type*} [NormedAddCommGroup X] {f : X → ℝ} (hf : LipschitzBound f) :
    ExpControlled (fun x => Real.exp (f x)) := by
  obtain ⟨C, hC⟩ := hf
  exact ExpControlled.exp_of_lipschitz hC

end LipschitzBound

end LipschitzBounds

section Grid

variable {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ)

private abbrev amplitude (k : Fin J) : ℝ := Real.sqrt (G.varianceAt θ k)
private abbrev spin (k : Fin J) (σ : Spins N) : ℝ := (G.character k).eval σ

private theorem spin_sq (k : Fin J) (σ : Spins N) : (spin G k σ) ^ 2 = 1 := by
  change ((G.character k).eval σ) ^ 2 = 1
  cases G.character k <;> simp only [GaussianSpinCharacter.eval, one_pow, mul_pow, Paper.spinSign_sq, mul_one]

private def energyLinear (σ : Spins N) : Drivers J →L[ℝ] ℝ :=
  ∑ k : Fin J, (amplitude G θ k * spin G k σ) • coordinate k

@[simp] private theorem energyLinear_apply (σ : Spins N) (z : Drivers J) :
    energyLinear G θ σ z = G.energy θ z σ := by
  simp only [energyLinear, sum_apply, smul_apply,
    smul_eq_mul, energy]
  exact Finset.sum_congr rfl fun k _ => by change _ * z k = _; ring

private theorem energy_lipschitz (σ : Spins N) : LipschitzBound (fun z => G.energy θ z σ) :=
  ⟨‖energyLinear G θ σ‖₊, by
    rw [show (fun z => G.energy θ z σ) = ⇑(energyLinear G θ σ) from
      (funext (energyLinear_apply G θ σ)).symm]
    exact (energyLinear G θ σ).lipschitzWith⟩

private abbrev revealed (i : Fin (K + 2)) (k : Fin J) : Prop :=
  (G.block k).val < i.val

private theorem revealed_last (k : Fin J) : revealed G (Fin.last (K + 1)) k :=
  (G.block k).isLt

private theorem suffix_eq_merge (i : Fin (K + 2)) (x y : Drivers J) :
    G.suffixPath i x y = merge (revealed G i) x y := by
  ext k
  simp [suffixPath, revealed]

private theorem mass_pos (i : ℕ) : 0 < G.mass i :=
  G.oldMass.1.trans_le (G.monotoneMass (Nat.zero_le _))

private theorem node_last (z : Drivers J) :
    G.node θ (Fin.last (K + 1)) z = Real.log (∑ σ, Real.exp (G.energy θ z σ)) := by
  simp [node, reversePotential]

private theorem node_step_raw (i : Fin (K + 1)) (z : Drivers J) :
    G.node θ i.castSucc z = Real.log
      (∫ y, Real.exp (G.mass i.val * G.node θ i.succ (G.replaceBlock i.val z y)) ∂γ J) /
        G.mass i.val := by
  have hi := i.isLt
  have h : K + 1 - i.val = (K - i.val) + 1 := by omega
  have h' : K + 1 - (i.val + 1) = K - i.val := by omega
  have h'' : K - (K - i.val) = i.val := by omega
  simp only [node, Fin.val_castSucc, Fin.val_succ, h, h', reversePotential, h'']

private theorem node_agree (i : Fin (K + 2)) (x y : Drivers J)
    (h : ∀ k, revealed G i k → x k = y k) : G.node θ i x = G.node θ i y := by
  revert x y
  induction i using Fin.reverseInduction with
  | last =>
    intro x y h
    have : x = y := by ext k; exact h k (revealed_last G k)
    rw [this]
  | cast i ih =>
    intro x y h
    simp only [node_step_raw]
    apply congrArg (fun s : ℝ => Real.log s / G.mass i.val)
    refine integral_congr_ae (.of_forall fun z => ?_)
    apply congrArg (fun u : ℝ => Real.exp (G.mass i.val * u))
    apply ih
    intro k hk
    have hk' : (G.block k).val < i.val + 1 := hk
    change (if (G.block k).val = i.val then z k else x k) =
      (if (G.block k).val = i.val then z k else y k)
    split_ifs with he
    · rfl
    · exact h k (show (G.block k).val < i.val by omega)

private theorem node_step (i : Fin (K + 1)) (z : Drivers J) :
    G.node θ i.castSucc z =
      Real.log (average (revealed G i.castSucc)
        (fun y => Real.exp (G.mass i.val * G.node θ i.succ y)) z) / G.mass i.val := by
  rw [node_step_raw, average]
  apply congrArg (fun s : ℝ => Real.log s / G.mass i.val)
  refine integral_congr_ae (.of_forall fun y => ?_)
  apply congrArg (fun u : ℝ => Real.exp (G.mass i.val * u))
  apply node_agree
  intro k hk
  have hk' : (G.block k).val < i.val + 1 := hk
  rw [merge_apply]
  change (if (G.block k).val = i.val then y k else z k) =
    (if (G.block k).val < i.val then z k else y k)
  split_ifs <;> first | rfl | omega

private theorem node_lipschitz (i : Fin (K + 2)) : LipschitzBound (G.node θ i) := by
  induction i using Fin.reverseInduction with
  | last =>
    classical
    let C := ∑ σ : Spins N, ‖energyLinear G θ σ‖₊
    have hLip (σ : Spins N) : LipschitzWith C (fun z => G.energy θ z σ) := by
      have hle : ‖energyLinear G θ σ‖₊ ≤ C :=
        Finset.single_le_sum (f := fun τ => ‖energyLinear G θ τ‖₊)
          (fun _ _ => zero_le) (Finset.mem_univ σ)
      rw [show (fun z => G.energy θ z σ) = ⇑(energyLinear G θ σ) from
        (funext (energyLinear_apply G θ σ)).symm]
      exact (energyLinear G θ σ).lipschitzWith.weaken hle
    refine ⟨C, LipschitzWith.of_le_add_mul C fun x y => ?_⟩
    let a := (C : ℝ) * dist x y
    have hpos (z : Drivers J) : 0 < ∑ σ : Spins N, Real.exp (G.energy θ z σ) :=
      Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
    have hle : ∑ σ : Spins N, Real.exp (G.energy θ x σ) ≤
        Real.exp a * ∑ σ : Spins N, Real.exp (G.energy θ y σ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [← Real.exp_add, Real.exp_le_exp, add_comm]
      exact (hLip σ).le_add_mul x y
    simp only [node_last]
    simpa only [Real.log_mul (Real.exp_ne_zero _) (hpos y).ne', Real.log_exp, add_comm] using
      Real.log_le_log (hpos x) hle
  | cast i ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨C, ?_⟩
    rw [funext (node_step G θ i)]
    exact log_average_lipschitz (revealed G i.castSucc) hC _ (mass_pos G _)

private theorem node_merge_of_le {i j : Fin (K + 2)} (hij : j ≤ i) (x y : Drivers J) :
    G.node θ j (merge (revealed G i) x y) = G.node θ j x :=
  node_agree G θ j _ _ fun k hk => by
    have hki : revealed G i k := lt_of_lt_of_le hk hij
    simp [hki]

private theorem previousMass_succ (i : Fin (K + 1)) :
    G.previousMass i.succ = G.mass i.val := by simp [previousMass]

private theorem sum_weight : ∑ i : Fin (K + 2), G.weight i = 1 := by
  have hp : ∑ i : Fin (K + 2), G.previousMass i = ∑ i : Fin (K + 1), G.mass i.val := by
    rw [Fin.sum_univ_succ]
    simp [previousMass]
  simp only [weight, Finset.sum_sub_distrib, hp]
  rw [Fin.sum_univ_castSucc]
  simp [G.spinMass]

private def tailStops (i : Fin (K + 2)) : Finset (Fin (K + 2)) :=
  Finset.univ.filter (fun j => i < j)

private theorem tailStops_last : tailStops (Fin.last (K + 1)) = ∅ := by
  ext j
  simp [tailStops, not_lt_of_ge (Fin.le_last j)]

private theorem tailStops_step (i : Fin (K + 1)) :
    tailStops i.castSucc = insert i.succ (tailStops i.succ) := by
  ext j
  simp only [tailStops, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Fin.lt_def, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
  omega

private def suffixDensity (i : Fin (K + 2)) (z : Drivers J) (σ : Spins N) : ℝ :=
  Real.exp (G.energy θ z σ - G.mass i.val * G.node θ i z -
    ∑ j ∈ tailStops i, G.weight j * G.node θ j z)

private theorem suffixDensity_controlled (i : Fin (K + 2)) (σ : Spins N) :
    ExpControlled (fun z => suffixDensity G θ i z σ) :=
  (((energy_lipschitz G θ σ).sub ((node_lipschitz G θ i).const_mul _)).sub
    (LipschitzBound.sum (tailStops i) _ fun j _ => (node_lipschitz G θ j).const_mul _)).exp

private def stepDensity (i : Fin (K + 1)) (z : Drivers J) : ℝ :=
  Real.exp (G.mass i.val * (G.node θ i.succ z - G.node θ i.castSucc z))

private theorem stepDensity_controlled (i : Fin (K + 1)) :
    ExpControlled (stepDensity G θ i) :=
  (((node_lipschitz G θ i.succ).sub (node_lipschitz G θ i.castSucc)).const_mul _).exp

private theorem suffixDensity_step (i : Fin (K + 1)) (z : Drivers J) (σ : Spins N) :
    suffixDensity G θ i.castSucc z σ = stepDensity G θ i z * suffixDensity G θ i.succ z σ := by
  have hmem : i.succ ∉ tailStops i.succ := by simp [tailStops]
  simp only [suffixDensity, stepDensity, ← Real.exp_add, tailStops_step, Finset.sum_insert hmem,
    Fin.val_castSucc, weight, previousMass_succ]
  congr 1
  ring

private theorem average_stepDensity (i : Fin (K + 1)) (x : Drivers J) :
    average (revealed G i.castSucc) (stepDensity G θ i) x = 1 := by
  let Z := average (revealed G i.castSucc) (fun z => Real.exp
    (G.mass i.val * G.node θ i.succ z)) x
  have hZ : 0 < Z := average_exp_pos (((node_lipschitz G θ i.succ).const_mul _).exp) _ _
  have hnode := node_step G θ i x
  change G.node θ i.castSucc x = Real.log Z / G.mass i.val at hnode
  have hm := (mass_pos G i.val).ne'
  have hlog : G.mass i.val * G.node θ i.castSucc x = Real.log Z := by
    rw [hnode, mul_comm, div_mul_cancel₀ _ hm]
  calc
    _ = Real.exp (-(G.mass i.val * G.node θ i.castSucc x)) * Z := by
      dsimp only [Z, average, stepDensity]
      rw [← integral_const_mul]
      apply integral_congr_ae
      refine .of_forall fun y => ?_
      dsimp only
      rw [node_merge_of_le G θ le_rfl, ← Real.exp_add]
      congr 1
      ring
    _ = 1 := by rw [hlog, Real.exp_neg, Real.exp_log hZ, inv_mul_cancel₀ hZ.ne']

section Moments

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def momentDensity (i : Fin (K + 2)) (v : Spins N → E) (z : Drivers J) : E :=
  ∑ σ, suffixDensity G θ i z σ • v σ

private theorem momentDensity_controlled (i : Fin (K + 2)) (v : Spins N → E) :
    ExpControlled (momentDensity G θ i v) :=
  ExpControlled.sum Finset.univ _ fun σ _ =>
    (suffixDensity_controlled G θ i σ).smul (ExpControlled.const (v σ))

private def prediction (i : Fin (K + 2)) (v : Spins N → E) (z : Drivers J) : E :=
  average (revealed G i) (momentDensity G θ i v) z

private theorem prediction_eq (i : Fin (K + 2)) (v : Spins N → ℝ) (z : Drivers J) :
    prediction G θ i v z = G.prefixExpectation θ i z (fun _ => v) := by
  unfold prediction momentDensity
  rw [average_sum Finset.univ (fun σ y => suffixDensity G θ i y σ • v σ)]
  · simp only [prefixExpectation, suffix_eq_merge, suffixDensity, tailStops, average,
      smul_eq_mul, mul_comm]
  · exact fun σ _ => (suffixDensity_controlled G θ i σ).smul (ExpControlled.const (v σ))

private theorem prediction_controlled (i : Fin (K + 2)) (v : Spins N → E) :
    ExpControlled (prediction G θ i v) :=
  (momentDensity_controlled G θ i v).average (revealed G i)

private theorem prediction_merge (i : Fin (K + 2)) (v : Spins N → E) (x y : Drivers J) :
    prediction G θ i v (merge (revealed G i) x y) = prediction G θ i v x := by
  unfold prediction average
  apply integral_congr_ae
  refine .of_forall fun z => congrArg (momentDensity G θ i v) ?_
  ext k
  by_cases hk : revealed G i k <;> simp [hk]

private abbrev partition (z : Drivers J) : ℝ :=
  ∑ σ : Spins N, Real.exp (G.energy θ z σ)

private theorem partition_pos (z : Drivers J) : 0 < partition G θ z :=
  QuantitativePaper.terminalPartition_pos _

private theorem merge_last (z y : Drivers J) : merge (revealed G (Fin.last (K + 1))) z y = z := by
  ext k
  rw [merge_apply, ite_eq_left (revealed_last G k)]

private theorem prediction_last [CompleteSpace E] (v : Spins N → E) (z : Drivers J) :
    prediction G θ (Fin.last (K + 1)) v z =
      (partition G θ z)⁻¹ • ∑ σ, Real.exp (G.energy θ z σ) • v σ := by
  simp only [prediction, average, merge_last G]
  rw [integral_const, probReal_univ, one_smul]
  unfold momentDensity
  simp only [suffixDensity, Fin.val_last, G.spinMass, one_mul, tailStops_last,
    Finset.sum_empty, sub_zero, node_last, Real.exp_sub,
    Real.exp_log (partition_pos G θ z), Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun σ _ => by rw [div_eq_mul_inv, mul_comm]

private theorem prediction_step (i : Fin (K + 1)) (v : Spins N → E)
    (x : Drivers J) :
    prediction G θ i.castSucc v x = average (revealed G i.castSucc)
      (fun y => stepDensity G θ i y • prediction G θ i.succ v y) x := by
  have hstep : momentDensity G θ i.castSucc v =
      fun z => stepDensity G θ i z • momentDensity G θ i.succ v z := by
    funext z
    simp only [momentDensity, suffixDensity_step, Finset.smul_sum, smul_smul]
  have hprefix (y z : Drivers J) :
      stepDensity G θ i (merge (revealed G i.succ) y z) = stepDensity G θ i y := by
    simp only [stepDensity, node_merge_of_le G θ le_rfl,
      node_merge_of_le G θ (Fin.castSucc_lt_succ (i := i)).le]
  unfold prediction
  rw [← average_average (momentDensity_controlled G θ i.castSucc v)
    (revealed G i.castSucc) (revealed G i.succ)
    (fun k hk => lt_trans hk (show i.castSucc.val < i.succ.val from Nat.lt_succ_self _)) x]
  apply congrArg (fun f => average (revealed G i.castSucc) f x)
  funext y
  rw [hstep, average_smul_prefix _ hprefix]

private theorem prediction_map [CompleteSpace E]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (i : Fin (K + 2)) (v : Spins N → E) (z : Drivers J) :
    L (prediction G θ i v z) = prediction G θ i (fun σ => L (v σ)) z := by
  unfold prediction
  rw [average_map (momentDensity_controlled G θ i v)]
  simp only [momentDensity, map_sum, map_smul]
  rfl

end Moments

private theorem prediction_one (i : Fin (K + 2)) (z : Drivers J) :
    prediction G θ i (fun _ => (1 : ℝ)) z = 1 := by
  induction i using Fin.reverseInduction generalizing z with
  | last =>
    rw [prediction_last]
    simpa only [smul_eq_mul, mul_one] using inv_mul_cancel₀ (partition_pos G θ z).ne'
  | cast i ih =>
    rw [prediction_step]
    simpa only [ih, smul_eq_mul, mul_one] using average_stepDensity G θ i z

end Grid

section Differentiation

variable {J : ℕ}

private abbrev DriverDual (J : ℕ) := Drivers J →L[ℝ] ℝ

private def precompose (P : Drivers J →L[ℝ] Drivers J) : DriverDual J →L[ℝ] DriverDual J :=
  (ContinuousLinearMap.compL ℝ (Drivers J) (Drivers J) ℝ).flip P

@[simp] private theorem precompose_apply (P : Drivers J →L[ℝ] Drivers J) (D : DriverDual J) :
    precompose P D = D.comp P := rfl

private theorem mask_comp (p q : Fin J → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ k, p k → q k) : (mask q).comp (mask p) = mask p := by
  apply ContinuousLinearMap.ext
  intro x
  ext k
  change mask q (mask p x) k = mask p x k
  by_cases hk : p k
  · simp [hk, hpq k hk]
  · by_cases hq : q k <;> simp [hk, hq]

private theorem hasFDerivAt_average (p : Fin J → Prop) [DecidablePred p]
    {F : Drivers J → ℝ} {D : Drivers J → DriverDual J}
    (hF : ExpControlled F) (hD : ExpControlled D)
    (hd : ∀ x, HasFDerivAt F (D x) x) (x : Drivers J) :
    HasFDerivAt (average p F) (average p (fun y => (D y).comp (mask p)) x) x := by
  have hg : ExpControlled (fun y => (D y).comp (mask p)) := hD.postcomp (precompose (mask p))
  obtain ⟨C, c, hC, hc, hb⟩ := hg.bound
  let A := C * Real.exp (c * (‖x‖ + 1))
  apply hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun z y => (D (merge p z y)).comp (mask p))
    (bound := fun y => A * Real.exp (c * ‖y‖)) (Metric.ball_mem_nhds x one_pos)
  · exact .of_forall fun z => (hF.slice p z).continuous.aestronglyMeasurable
  · exact (hF.slice p x).integrable
  · exact (hg.slice p x).continuous.aestronglyMeasurable
  · refine .of_forall fun y z hz => (hb (merge p z y)).trans ?_
    have hz' : ‖z‖ ≤ ‖x‖ + 1 := by
      have hdist : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
      linarith [norm_sub_norm_le z x]
    dsimp only [A]
    rw [mul_assoc, ← Real.exp_add, ← mul_add]
    gcongr
    exact (norm_merge_le p z y).trans (by gcongr)
  · exact (integrable_exp_norm c).const_mul A
  · exact .of_forall fun y z _ => (hd (merge p z y)).comp z (hasFDerivAt_merge p z y)

private theorem hasFDerivAt_log_average (p : Fin J → Prop) [DecidablePred p]
    {F : Drivers J → ℝ} {D : Drivers J → DriverDual J} (hF : LipschitzBound F)
    (hD : ExpControlled D) (hd : ∀ x, HasFDerivAt F (D x) x)
    (m : ℝ) (hm : 0 < m) (x : Drivers J) :
    let e := fun y => Real.exp (m * F y)
    let Z := average p e x
    HasFDerivAt (fun z => Real.log (average p e z) / m)
      (average p (fun y => (e y / Z) • (D y).comp (mask p)) x) x := by
  let e := fun y => Real.exp (m * F y)
  let Z := average p e x
  have he : ExpControlled e := (hF.const_mul m).exp
  have he' : ExpControlled (fun y => (e y * m) • D y) :=
    (he.mul (ExpControlled.const m)).smul hD
  have hderiv (y : Drivers J) : HasFDerivAt e ((e y * m) • D y) y := by
    simpa only [e, smul_smul] using ((hd y).const_mul m).exp
  have hav := hasFDerivAt_average p he he' hderiv x
  have hZ : 0 < Z := average_exp_pos he p x
  have hlog := (hav.log hZ.ne').const_smul m⁻¹
  change HasFDerivAt (fun z => Real.log (average p e z) / m)
      (average p (fun y => (e y / Z) • (D y).comp (mask p)) x) x
  rw [show (fun z => Real.log (average p e z) / m) =
      (m⁻¹ • fun z => Real.log (average p e z)) from
    funext fun z => by simp [div_eq_mul_inv, mul_comm]]
  have hEq : average p (fun y => (e y / Z) • (D y).comp (mask p)) x =
      m⁻¹ • Z⁻¹ • average p (fun y => ((e y * m) • D y).comp (mask p)) x := by
    simp only [average, ← integral_smul, ContinuousLinearMap.smul_comp, smul_smul, div_eq_mul_inv]
    apply integral_congr_ae
    refine .of_forall fun y =>
      congrArg (fun c : ℝ => c • (D (merge p x y)).comp (mask p)) ?_
    field_simp [hm.ne']
  rw [hEq]
  exact hlog

end Differentiation

section NodeDerivative

variable {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ)

private def nodeLinear (i : Fin (K + 2)) (z : Drivers J) : DriverDual J :=
  precompose (mask (revealed G i)) (prediction G θ i (energyLinear G θ) z)

private theorem nodeLinear_controlled (i : Fin (K + 2)) :
    ExpControlled (nodeLinear G θ i) :=
  (prediction_controlled G θ i (energyLinear G θ)).postcomp (precompose (mask (revealed G i)))

private theorem node_hasFDerivAt (i : Fin (K + 2)) (x : Drivers J) :
    HasFDerivAt (G.node θ i) (nodeLinear G θ i x) x := by
  induction i using Fin.reverseInduction generalizing x with
  | last =>
    have hp : HasFDerivAt (partition G θ)
        (∑ σ : Spins N, Real.exp (G.energy θ x σ) • energyLinear G θ σ) x := by
      apply HasFDerivAt.fun_sum
      intro σ _
      have h : HasFDerivAt (fun z => G.energy θ z σ) (energyLinear G θ σ) x := by
        simp_rw [← energyLinear_apply]
        exact (energyLinear G θ σ).hasFDerivAt
      exact h.exp
    rw [funext (node_last G θ), nodeLinear, prediction_last, precompose_apply]
    have hmask : mask (revealed G (Fin.last (K + 1))) =
        ContinuousLinearMap.id ℝ (Drivers J) := by
      apply ContinuousLinearMap.ext
      intro y
      ext k
      exact (mask_apply _ y k).trans (ite_eq_left (revealed_last G k))
    rw [hmask, ContinuousLinearMap.comp_id]
    exact hp.log (partition_pos G θ x).ne'
  | cast i ih =>
    let p := revealed G i.castSucc
    let m := G.mass i.val
    let e := fun z => Real.exp (m * G.node θ i.succ z)
    let Z := average p e x
    have he : ExpControlled e := ((node_lipschitz G θ i.succ).const_mul m).exp
    have hZ : 0 < Z := average_exp_pos he p x
    have hlog : G.node θ i.castSucc x = Real.log Z / m := node_step G θ i x
    have hmass := (mass_pos G i.val).ne'
    have hz : Real.exp (m * G.node θ i.castSucc x) = Z := by
      rw [hlog, mul_comm, div_mul_cancel₀ _ hmass, Real.exp_log hZ]
    have h := hasFDerivAt_log_average p (node_lipschitz G θ i.succ)
      (nodeLinear_controlled G θ i.succ) ih m (mass_pos G _) x
    rw [funext (node_step G θ i)]
    convert h using 1
    change nodeLinear G θ i.castSucc x =
      average p (fun y => (e y / Z) • (nodeLinear G θ i.succ y).comp (mask p)) x
    have hprod := (stepDensity_controlled G θ i).smul
      (prediction_controlled G θ i.succ (energyLinear G θ))
    rw [nodeLinear, prediction_step, average_map hprod]
    unfold average
    apply integral_congr_ae
    refine .of_forall fun y => ?_
    simp only [map_smul, precompose_apply, nodeLinear, ContinuousLinearMap.comp_assoc]
    rw [mask_comp p (revealed G i.succ) (fun k hk => Nat.lt_succ_of_lt hk)]
    dsimp only [stepDensity, e]
    rw [node_merge_of_le G θ (i := i.castSucc) le_rfl, mul_sub, Real.exp_sub, hz]

end NodeDerivative

section SingleDensity

variable {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ)

private def logDensity (σ : Spins N) (z : Drivers J) : ℝ :=
  G.energy θ z σ - ∑ i : Fin (K + 2), G.weight i * G.node θ i z

private def density (σ : Spins N) (z : Drivers J) : ℝ := Real.exp (logDensity G θ σ z)

private theorem density_controlled (σ : Spins N) : ExpControlled (density G θ σ) :=
  ((energy_lipschitz G θ σ).sub
    (LipschitzBound.sum Finset.univ _ fun i _ => (node_lipschitz G θ i).const_mul _)).exp

private def prefixFactor (i : Fin (K + 2)) (z : Drivers J) : ℝ :=
  Real.exp (G.mass i.val * G.node θ i z -
    ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) => j ≤ i), G.weight j * G.node θ j z)

private theorem prefixFactor_merge (i : Fin (K + 2)) (x y : Drivers J) :
    prefixFactor G θ i (merge (revealed G i) x y) = prefixFactor G θ i x := by
  have hs : ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) => j ≤ i),
      G.weight j * G.node θ j (merge (revealed G i) x y) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (K + 2) => j ≤ i), G.weight j * G.node θ j x := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [node_merge_of_le G θ (Finset.mem_filter.mp hj).2]
  rw [prefixFactor, prefixFactor, node_merge_of_le G θ le_rfl, hs]

private theorem prefixFactor_zero (z : Drivers J) : prefixFactor G θ 0 z = 1 := by
  have hf : Finset.univ.filter (fun j : Fin (K + 2) => j ≤ 0) = {0} := by
    ext j
    simp
  unfold prefixFactor
  rw [hf]
  simp [weight, previousMass]

private theorem density_eq (i : Fin (K + 2)) (σ : Spins N) (z : Drivers J) :
    density G θ σ z = prefixFactor G θ i z * suffixDensity G θ i z σ := by
  have hs := Finset.sum_filter_add_sum_filter_not (s := (Finset.univ : Finset (Fin (K + 2))))
    (fun j => j ≤ i) (fun j => G.weight j * G.node θ j z)
  simp only [not_le] at hs
  unfold density logDensity prefixFactor suffixDensity tailStops
  rw [← Real.exp_add, ← hs]
  congr 1
  ring

private def fullMoment (v : Spins N → ℝ) (z : Drivers J) : ℝ :=
  ∑ σ, density G θ σ z * v σ

private theorem fullMoment_controlled (v : Spins N → ℝ) : ExpControlled (fullMoment G θ v) :=
  ExpControlled.sum Finset.univ _ fun σ _ => (density_controlled G θ σ).mul (ExpControlled.const _)

private theorem single_prefix_integral (i : Fin (K + 2)) (v : Spins N → ℝ)
    {a : Drivers J → ℝ} (hA : ExpControlled a)
    (ha : ∀ x y, a (merge (revealed G i) x y) = a x) :
    G.singleExpectation θ (fun z σ => a z * v σ) =
      ∫ z, a z * (prefixFactor G θ i z * prediction G θ i v z) ∂γ J := by
  have hmoment : (fun z => a z * fullMoment G θ v z) =
      (fun z => (a z * prefixFactor G θ i z) * momentDensity G θ i v z) := by
    funext z
    simp only [fullMoment, momentDensity, smul_eq_mul, density_eq G θ i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  have hint (σ : Spins N) : Integrable (fun z => a z * (density G θ σ z * v σ)) (γ J) :=
    (hA.mul ((density_controlled G θ σ).mul (ExpControlled.const _))).integrable
  calc
    _ = ∫ z, a z * fullMoment G θ v z ∂γ J := by
      unfold singleExpectation fullMoment
      simp only [Finset.mul_sum]
      rw [integral_finsetSum _ (fun σ _ => hint σ)]
      refine Finset.sum_congr rfl fun σ _ => integral_congr_ae (.of_forall fun z => ?_)
      change (a z * v σ) * density G θ σ z = a z * (density G θ σ z * v σ)
      ring
    _ = ∫ z, average (revealed G i) (fun y => a y * fullMoment G θ v y) z ∂γ J :=
      (integral_merge (hA.mul (fullMoment_controlled G θ v)) _).symm
    _ = _ := by
      simp_rw [hmoment]
      apply integral_congr_ae
      refine .of_forall fun x => ?_
      have hprefix (y z : Drivers J) :
          a (merge (revealed G i) y z) * prefixFactor G θ i (merge (revealed G i) y z) =
            a y * prefixFactor G θ i y := by rw [ha, prefixFactor_merge]
      change average (revealed G i)
        (fun z => (a z * prefixFactor G θ i z) • momentDensity G θ i v z) x = _
      rw [average_smul_prefix _ hprefix]
      change (a x * prefixFactor G θ i x) * prediction G θ i v x = _
      ring

private theorem single_one : G.singleExpectation θ (fun _ _ => 1) = 1 := by
  simpa only [mul_one, one_mul, prefixFactor_zero, prediction_one, integral_const,
    probReal_univ, one_smul] using
    (single_prefix_integral G θ 0 (fun _ => 1) (ExpControlled.const (1 : ℝ)) (fun _ _ => rfl))

private theorem single_prediction (i : Fin (K + 2)) (v : Spins N → ℝ) :
    G.singleExpectation θ (fun z σ => prediction G θ i v z * v σ) =
      G.singleExpectation θ (fun z _ => (prediction G θ i v z) ^ 2) := by
  rw [single_prefix_integral G θ i v (prediction_controlled G θ i v) (prediction_merge G θ i v)]
  have hc := (prediction_controlled G θ i v).mul (prediction_controlled G θ i v)
  have ha (x y : Drivers J) :
      prediction G θ i v (merge (revealed G i) x y) * prediction G θ i v (merge (revealed G i) x y) =
        prediction G θ i v x * prediction G θ i v x := by rw [prediction_merge]
  have h := single_prefix_integral G θ i (fun _ => 1) hc ha
  simp only [mul_one, prediction_one] at h
  simp_rw [pow_two, h]
  apply integral_congr_ae
  exact .of_forall fun z => by ring

private def logDensityLinear (σ : Spins N) (z : Drivers J) : DriverDual J :=
  energyLinear G θ σ - ∑ i : Fin (K + 2), G.weight i • nodeLinear G θ i z

private theorem logDensity_hasFDerivAt (σ : Spins N) (z : Drivers J) :
    HasFDerivAt (logDensity G θ σ) (logDensityLinear G θ σ z) z := by
  have he : HasFDerivAt (fun x => G.energy θ x σ) (energyLinear G θ σ) z := by
    simp_rw [← energyLinear_apply]
    exact (energyLinear G θ σ).hasFDerivAt
  have hs : HasFDerivAt (fun x => ∑ i : Fin (K + 2), G.weight i * G.node θ i x)
      (∑ i : Fin (K + 2), G.weight i • nodeLinear G θ i z) z :=
    HasFDerivAt.fun_sum fun i _ => (node_hasFDerivAt G θ i z).const_mul (G.weight i)
  exact he.sub hs

private theorem logDensityLinear_controlled (σ : Spins N) :
    ExpControlled (logDensityLinear G θ σ) := by
  have hs : ExpControlled (fun z => ∑ i : Fin (K + 2), G.weight i • nodeLinear G θ i z) :=
    ExpControlled.sum Finset.univ _ fun i _ => (ExpControlled.const _).smul (nodeLinear_controlled G θ i)
  change ExpControlled (fun z => energyLinear G θ σ - ∑ i : Fin (K + 2), G.weight i • nodeLinear G θ i z)
  simpa only [sub_eq_add_neg, neg_one_smul] using
    (ExpControlled.const (energyLinear G θ σ)).add ((ExpControlled.const (-1 : ℝ)).smul hs)

private theorem density_hasFDerivAt (σ : Spins N) (z : Drivers J) :
    HasFDerivAt (density G θ σ) (density G θ σ z • logDensityLinear G θ σ z) z :=
  (logDensity_hasFDerivAt G θ σ z).exp

private theorem density_stein (k : Fin J) (σ : Spins N) :
    (∫ z, z k * density G θ σ z ∂γ J) =
      ∫ z, density G θ σ z * logDensityLinear G θ σ z (EuclideanSpace.single k 1) ∂γ J := by
  have hc := density_controlled G θ σ
  have hdc := hc.smul (logDensityLinear_controlled G θ σ)
  have hcd : ContDiff ℝ 1 (density G θ σ) :=
    contDiff_one_iff_hasFDerivAt.mpr ⟨_, hdc.continuous, density_hasFDerivAt G θ σ⟩
  obtain ⟨A, a, hA, ha, h₁⟩ := hc.bound
  obtain ⟨B, b, hB, hb, h₂⟩ := hdc.bound
  have hf (z : Drivers J) : |density G θ σ z| ≤ max A B * Real.exp (max a b * ‖z‖) := by
    rw [← Real.norm_eq_abs]
    refine (h₁ z).trans ?_
    gcongr <;> exact le_max_left _ _
  have hg (z : Drivers J) :
      ‖gradient (density G θ σ) z‖ ≤ max A B * Real.exp (max a b * ‖z‖) := by
    rw [gradient, LinearIsometryEquiv.norm_map, (density_hasFDerivAt G θ σ z).fderiv]
    refine (h₂ z).trans ?_
    gcongr <;> exact le_max_right _ _
  have h := SYK.gaussian_ibp_coord _ k hcd _ _ hf hg
  rw [gaussian_eq] at h
  refine h.trans (integral_congr_ae (.of_forall fun z => ?_))
  dsimp only
  rw [SYK.gradient_coord_eq, (density_hasFDerivAt G θ σ z).fderiv]
  rfl

end SingleDensity

section CoordinateIdentity

variable {N J K : ℕ} (G : GaussianVarianceGrid N J K) (θ : ℝ)

private def seenPrediction (i : Fin (K + 2)) (k : Fin J) (z : Drivers J) : ℝ :=
  if revealed G i k then prediction G θ i (spin G k) z else 0

private theorem seenPrediction_controlled (i : Fin (K + 2)) (k : Fin J) :
    ExpControlled (seenPrediction G θ i k) := by
  unfold seenPrediction
  split_ifs
  · exact prediction_controlled G θ i (spin G k)
  · exact ExpControlled.const 0

private theorem energyLinear_single (k : Fin J) (σ : Spins N) :
    energyLinear G θ σ (EuclideanSpace.single k 1) = amplitude G θ k * spin G k σ := by
  rw [energyLinear_apply, energy, Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
  · simp
  · intro j _ hj
    simp [hj]

private theorem nodeLinear_single (i : Fin (K + 2)) (k : Fin J) (z : Drivers J) :
    nodeLinear G θ i z (EuclideanSpace.single k 1) =
      amplitude G θ k * seenPrediction G θ i k z := by
  have hm : mask (revealed G i) (EuclideanSpace.single k 1) =
      if revealed G i k then EuclideanSpace.single k 1 else 0 := by
    ext j
    rw [mask_apply]
    by_cases hj : j = k
    · subst j
      by_cases hk : revealed G i k <;> simp [hk]
    · by_cases hk : revealed G i k <;> simp [hk, hj]
  rw [nodeLinear, precompose_apply, ContinuousLinearMap.comp_apply, hm, seenPrediction]
  split_ifs
  · change (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single k 1))
        (prediction G θ i (energyLinear G θ) z) =
        amplitude G θ k * prediction G θ i (spin G k) z
    rw [prediction_map]
    simp only [ContinuousLinearMap.apply_apply, energyLinear_single]
    let L : ℝ →L[ℝ] ℝ := amplitude G θ k • ContinuousLinearMap.id ℝ ℝ
    exact (prediction_map G θ L i (spin G k) z).symm
  · simp

private theorem logDensityLinear_single (k : Fin J) (σ : Spins N) (z : Drivers J) :
    logDensityLinear G θ σ z (EuclideanSpace.single k 1) = amplitude G θ k *
      (spin G k σ - ∑ i : Fin (K + 2), G.weight i * seenPrediction G θ i k z) := by
  simp only [logDensityLinear, sub_apply, sum_apply, smul_apply,
    smul_eq_mul, energyLinear_single, nodeLinear_single, mul_sub, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem single_sum {ι : Type*} (s : Finset ι)
    (f : ι → Drivers J → Spins N → ℝ)
    (hf : ∀ i ∈ s, ∀ σ, ExpControlled (fun z => f i z σ)) :
    G.singleExpectation θ (fun z σ => ∑ i ∈ s, f i z σ) =
      ∑ i ∈ s, G.singleExpectation θ (f i) := by
  unfold singleExpectation
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun σ _ =>
    integral_finsetSum s fun i hi => ((hf i hi σ).mul (density_controlled G θ σ)).integrable

private theorem single_sub (f g : Drivers J → Spins N → ℝ)
    (hf : ∀ σ, ExpControlled (fun z => f z σ)) (hg : ∀ σ, ExpControlled (fun z => g z σ)) :
    G.singleExpectation θ (fun z σ => f z σ - g z σ) =
      G.singleExpectation θ f - G.singleExpectation θ g := by
  unfold singleExpectation
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [sub_mul]
  exact integral_sub (((hf σ).mul (density_controlled G θ σ)).integrable)
    (((hg σ).mul (density_controlled G θ σ)).integrable)

private theorem single_const_mul (a : ℝ) (f : Drivers J → Spins N → ℝ) :
    G.singleExpectation θ (fun z σ => a * f z σ) = a * G.singleExpectation θ f := by
  simp only [singleExpectation, mul_assoc, integral_const_mul, Finset.mul_sum]

private def cutoffVarianceFactor (i : Fin (K + 2)) (k : Fin J) : ℝ :=
  1 - if revealed G i k then G.singleExpectation θ (fun z _ =>
    (G.prefixExpectation θ i z (fun _ => spin G k)) ^ 2) else 0

private theorem single_seenPrediction (i : Fin (K + 2)) (k : Fin J) :
    G.singleExpectation θ (fun z σ => seenPrediction G θ i k z * spin G k σ) =
      1 - cutoffVarianceFactor G θ i k := by
  unfold seenPrediction cutoffVarianceFactor
  split_ifs
  · simp only [sub_sub_cancel]
    simp_rw [← prediction_eq]
    exact single_prediction G θ i (spin G k)
  · simp [singleExpectation]

private theorem single_coordinate (k : Fin J) :
    G.singleExpectation θ (fun z σ => z k * spin G k σ) =
      amplitude G θ k * ∑ i : Fin (K + 2), G.weight i * cutoffVarianceFactor G θ i k := by
  have hstein :
      G.singleExpectation θ (fun z σ => z k * spin G k σ) =
        G.singleExpectation θ (fun z σ =>
          spin G k σ * logDensityLinear G θ σ z (EuclideanSpace.single k 1)) := by
    unfold singleExpectation
    apply Finset.sum_congr rfl
    intro σ _
    change (∫ z, (z k * spin G k σ) * density G θ σ z ∂γ J) =
      ∫ z, (spin G k σ * logDensityLinear G θ σ z (EuclideanSpace.single k 1)) * density G θ σ z ∂γ J
    calc
      _ = spin G k σ * ∫ z, z k * density G θ σ z ∂γ J := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun z => by ring)
      _ = spin G k σ * ∫ z, density G θ σ z * logDensityLinear G θ σ z (EuclideanSpace.single k 1) ∂γ J :=
        congrArg (spin G k σ * ·) (density_stein G θ k σ)
      _ = _ := by
        rw [← integral_const_mul]
        exact integral_congr_ae (.of_forall fun z => by ring)
  let f := fun (i : Fin (K + 2)) (z : Drivers J) (σ : Spins N) =>
    G.weight i * (seenPrediction G θ i k z * spin G k σ)
  have hf (i : Fin (K + 2)) (σ : Spins N) : ExpControlled (fun z => f i z σ) :=
    (ExpControlled.const _).mul ((seenPrediction_controlled G θ i k).mul (ExpControlled.const _))
  have hscore (z : Drivers J) (σ : Spins N) :
      spin G k σ * logDensityLinear G θ σ z (EuclideanSpace.single k 1) =
        amplitude G θ k * (1 - ∑ i : Fin (K + 2), f i z σ) := by
    rw [logDensityLinear_single, ← mul_left_comm, mul_sub, ← pow_two, spin_sq, Finset.mul_sum]
    congr 2
    exact Finset.sum_congr rfl fun i _ => by dsimp only [f]; ring
  simp_rw [hstein, hscore, single_const_mul]
  rw [single_sub G θ _ _ (fun _ => ExpControlled.const _) (fun σ =>
      ExpControlled.sum Finset.univ _ fun i _ => hf i σ),
    single_one, single_sum G θ _ _ (fun i _ σ => hf i σ)]
  dsimp only [f]
  simp_rw [single_const_mul, single_seenPrediction, mul_sub, mul_one, Finset.sum_sub_distrib,
    sum_weight G]
  ring

private theorem coordinate_controlled (k : Fin J) : ExpControlled (fun z : Drivers J => z k) := by
  refine ⟨(coordinate k).continuous, 1, 1, zero_le_one, zero_le_one, fun z => ?_⟩
  simp only [one_mul]
  exact (PiLp.norm_apply_le z k).trans (by linarith [Real.add_one_le_exp ‖z‖])

private theorem single_energySecondDerivative :
    G.singleExpectation θ (G.energySecondDerivative θ) =
      -∑ k : Fin J, (G.energyCoefficient θ k) ^ 2 *
        ∑ i : Fin (K + 2), G.weight i * cutoffVarianceFactor G θ i k := by
  let c := fun k : Fin J => -(G.energyCoefficient θ k) ^ 2 / amplitude G θ k
  have hE : G.energySecondDerivative θ = fun z σ =>
      ∑ k, c k * (z k * spin G k σ) := by
    funext z σ
    unfold energySecondDerivative
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : G.slope k = 0
    · simp [c, energyCoefficient, hk]
    · simp only [hk, ite_false, c, spin]
      ring
  rw [hE, single_sum G θ Finset.univ _ (fun k _ σ =>
    (ExpControlled.const (c k)).mul ((coordinate_controlled k).mul (ExpControlled.const (spin G k σ))))]
  simp_rw [single_const_mul, single_coordinate, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  dsimp only [c]
  by_cases hk : amplitude G θ k = 0
  · have he : G.energyCoefficient θ k = 0 := by
      simp [energyCoefficient, hk]
    simp [hk, he]
  · rw [← mul_assoc, div_mul_cancel₀ _ hk]
    ring

end CoordinateIdentity

end SKUpper

open SKUpper in
public theorem SKUpper.affineVarianceConcavityCutoffIntegrationByParts_of_deps :
    SKUpper.AffineVarianceConcavityPrefixMartingaleOrthogonalityStatement →
      SKUpper.AffineVarianceConcavityCutoffIntegrationByPartsStatement := by
  intro horth _ N J K G θ hθ
  rw [single_energySecondDerivative]
  have hpair (i : Fin (K + 2)) :
      G.pairExpectation θ i (G.contrastGradientSq θ i) =
        2 * ∑ k : Fin J, (G.energyCoefficient θ k) ^ 2 * cutoffVarianceFactor G θ i k :=
    (horth G θ hθ i).2
  simp_rw [hpair, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin (K + 2))))]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro i _
  ring
