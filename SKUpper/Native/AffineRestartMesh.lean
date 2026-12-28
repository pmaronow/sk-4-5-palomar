module
public import SKUpper.Marked.ComparisonRootGrid
public import FRSB.PotentialMeasureContinuity
public import FRSB.CDFMeasureExt
public import Paper.ParisiSchemeMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section
noncomputable section

open Set Filter MeasureTheory
open scoped Topology
open SpinGlass.Targets

namespace SKUpper

def affineRestartMeshNode (a : Level) (k p : ℕ) : ℝ :=
  (a : ℝ) * (min (p - 1) k : ℕ) / k +
    (1 - (a : ℝ)) * (min (p - (k + 1)) k : ℕ) / k

theorem affineRestartMeshNode_monotone (a : Level) (k : ℕ) :
    Monotone (affineRestartMeshNode a k) := by
  intro p r hpr
  unfold affineRestartMeshNode
  gcongr
  · exact a.property.1
  · exact sub_nonneg.mpr a.property.2

@[simp] theorem affineRestartMeshNode_zero (a : Level) (k : ℕ) :
    affineRestartMeshNode a k 0 = 0 := by simp [affineRestartMeshNode]

@[simp] theorem affineRestartMeshNode_one (a : Level) (k : ℕ) :
    affineRestartMeshNode a k 1 = 0 := by simp [affineRestartMeshNode]

theorem affineRestartMeshNode_top (a : Level) (k : ℕ) (hk : k ≠ 0)
    (p : ℕ) (hp : 2 * k + 1 ≤ p) : affineRestartMeshNode a k p = 1 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  simp only [affineRestartMeshNode, min_eq_right (show k ≤ p - 1 by omega),
    min_eq_right (show k ≤ p - (k + 1) by omega), mul_div_cancel_right₀ _ hk']
  ring

theorem affineRestartMeshNode_step (a : Level) (k : ℕ) (hk : 0 < k) (p : ℕ) :
    affineRestartMeshNode a k (p + 1) - affineRestartMeshNode a k p ≤ 1 / (k : ℝ) := by
  have step (c : ℕ) : ((min (p + 1 - c) k : ℕ) : ℝ) ≤ ((min (p - c) k : ℕ) : ℝ) + 1 := by
    have h : min (p + 1 - c) k ≤ min (p - c) k + 1 := by omega
    exact_mod_cast h
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h₀ := mul_le_mul_of_nonneg_left (step 1) a.property.1
  have h₁ := mul_le_mul_of_nonneg_left (step (k + 1)) (sub_nonneg.mpr a.property.2)
  have hsum := add_le_add h₀ h₁
  unfold affineRestartMeshNode
  rw [← add_div, ← add_div, ← sub_div, div_le_div_iff_of_pos_right hk']
  linarith

theorem affineRestartMeshNode_tail (a : Level) (k : ℕ) (hk : 0 < k)
    (j : ℕ) (hj : j ≤ k) :
    affineRestartMeshNode a k (2 * k + 1 - j) = (rowGridLevel a k j : ℝ) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj
  have h₀ : min (2 * k + 1 - j - 1) k = k := by omega
  have h₁ : min (2 * k + 1 - j - (k + 1)) k = k - j := by omega
  have ha : 0 ≤ 1 - (a : ℝ) := sub_nonneg.mpr a.property.2
  have hd : 0 ≤ (1 - (a : ℝ)) * (j : ℝ) / k := by positivity
  have hu : (1 - (a : ℝ)) * (j : ℝ) / k ≤ 1 - (a : ℝ) := by
    exact (div_le_iff₀ hk').2 (mul_le_mul_of_nonneg_left hj' (by linarith [a.property.2]))
  have hmem : 1 - (1 - (a : ℝ)) * (j : ℝ) / k ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [a.property.1], by linarith⟩
  have hproj := congrArg Subtype.val (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) hmem)
  rw [rowGridLevel, hproj, affineRestartMeshNode, h₀, h₁, Nat.cast_sub hj]
  field_simp
  ring

def affineRestartMeshMass (μ : Paper.ParisiMeasure) (a : Level) (k p : ℕ) : ℝ :=
  if p = 0 then 0 else Paper.parisiCDF μ (affineRestartMeshNode a k p)

theorem affineRestartMeshMass_monotone (μ : Paper.ParisiMeasure) (a : Level) (k : ℕ) :
    Monotone (affineRestartMeshMass μ a k) := by
  intro p r hpr
  by_cases hp : p = 0
  · by_cases hr : r = 0
    · simp [affineRestartMeshMass, hp, hr]
    · simpa [affineRestartMeshMass, hp, hr] using
        Paper.parisiCDF_nonneg μ (affineRestartMeshNode a k r)
  · have hr : r ≠ 0 := by omega
    simpa [affineRestartMeshMass, hp, hr] using
      Paper.parisiCDF_monotone μ (affineRestartMeshNode_monotone a k hpr)

def affineRestartScheme (μ : Paper.ParisiMeasure) (a : Level) (k : ℕ) (hk : 0 < k) :
    RSBScheme (2 * k) where
  m := affineRestartMeshMass μ a k
  m_zero := by simp [affineRestartMeshMass]
  m_top := by
    simp only [affineRestartMeshMass, show 2 * k + 1 ≠ 0 by omega, ite_false]
    rw [affineRestartMeshNode_top a k hk.ne' _ le_rfl]
    exact Paper.parisiCDF_eq_one_of_one_le μ le_rfl
  m_mono p _ := affineRestartMeshMass_monotone μ a k (Nat.le_succ p)
  q := affineRestartMeshNode a k
  q_zero := affineRestartMeshNode_zero a k
  q_top := affineRestartMeshNode_top a k hk.ne' _ (by omega)
  q_mono p _ := affineRestartMeshNode_monotone a k (Nat.le_succ p)

theorem affineRestartScheme_tail_node (μ : Paper.ParisiMeasure) (a : Level)
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j ≤ k) :
    (affineRestartScheme μ a k hk).q (2 * k + 1 - j) = (rowGridLevel a k j : ℝ) :=
  affineRestartMeshNode_tail a k hk j hj

theorem affineRestartScheme_tail_mass (μ : Paper.ParisiMeasure) (a : Level)
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j < k) :
    (affineRestartScheme μ a k hk).m (2 * k - j) =
      Paper.parisiCDF μ (rowGridLevel a k (j + 1)) := by
  change affineRestartMeshMass μ a k (2 * k - j) = _
  rw [affineRestartMeshMass, ite_eq_right (by omega),
    show 2 * k - j = 2 * k + 1 - (j + 1) by omega,
    affineRestartMeshNode_tail a k hk _ (by omega)]

private theorem affineRestartIndexExists (a : Level) (k : ℕ) (hk : 0 < k) (x : Level) :
    ∃ p : ℕ, p ≤ 2 * k + 1 ∧ (x : ℝ) ≤ affineRestartMeshNode a k p :=
  ⟨2 * k + 1, le_rfl, by
    rw [affineRestartMeshNode_top a k hk.ne' _ le_rfl]
    exact x.property.2⟩

private def affineRestartIndex (a : Level) (k : ℕ) (hk : 0 < k) (x : Level) : ℕ :=
  Nat.find (affineRestartIndexExists a k hk x)

private theorem affineRestartIndex_spec (a : Level) (k : ℕ) (hk : 0 < k) (x : Level) :
    affineRestartIndex a k hk x ≤ 2 * k + 1 ∧
      (x : ℝ) ≤ affineRestartMeshNode a k (affineRestartIndex a k hk x) :=
  Nat.find_spec (affineRestartIndexExists a k hk x)

private theorem affineRestartIndex_le_iff (a : Level) (k : ℕ) (hk : 0 < k)
    (x : Level) (p : ℕ) :
    affineRestartIndex a k hk x ≤ p ↔ (x : ℝ) ≤ affineRestartMeshNode a k p := by
  refine ⟨fun h => (affineRestartIndex_spec a k hk x).2.trans
    ((affineRestartMeshNode_monotone a k) h), fun h => ?_⟩
  by_cases hp : p ≤ 2 * k + 1
  · exact Nat.find_min' (affineRestartIndexExists a k hk x) ⟨hp, h⟩
  · exact (affineRestartIndex_spec a k hk x).1.trans (by omega)

private def affineRestartRound (a : Level) (k : ℕ) (hk : 0 < k) (x : Level) : Level :=
  let q := affineRestartMeshNode a k
  ⟨q (affineRestartIndex a k hk x), by
    constructor
    · simpa [q] using (affineRestartMeshNode_monotone a k)
        (Nat.zero_le (affineRestartIndex a k hk x))
    · have h := (affineRestartMeshNode_monotone a k) (affineRestartIndex_spec a k hk x).1
      rw [affineRestartMeshNode_top a k hk.ne' _ le_rfl] at h
      exact h⟩

private theorem measurable_affineRestartRound (a : Level) (k : ℕ) (hk : 0 < k) :
    Measurable (affineRestartRound a k hk) := by
  have hidx : Monotone (affineRestartIndex a k hk) := by
    intro x y hxy
    apply (affineRestartIndex_le_iff a k hk x _).2
    exact (show (x : ℝ) ≤ (y : ℝ) from hxy).trans (affineRestartIndex_spec a k hk y).2
  let node := fun j => projIcc 0 1 (by norm_num) (affineRestartMeshNode a k j)
  have he : affineRestartRound a k hk = node ∘ affineRestartIndex a k hk := by
    funext x
    exact (projIcc_of_mem (by norm_num : (0 : ℝ) ≤ 1) (affineRestartRound a k hk x).property).symm
  rw [he]
  exact (measurable_of_countable node).comp hidx.measurable

private theorem affineRestartRound_eq_scheme (μ : Paper.ParisiMeasure)
    (a : Level) (k : ℕ) (hk : 0 < k) :
    μ.map (affineRestartRound a k hk) = Paper.parisiSchemeMeasure (affineRestartScheme μ a k hk) := by
  let s := affineRestartScheme μ a k hk
  apply FRSB.eq_of_parisiCDF_ae_eq
  apply Eventually.of_forall
  intro t
  by_cases ht₀ : t < 0
  · rw [FRSB.parisiCDF_eq_zero_of_lt_zero _ ht₀, FRSB.parisiCDF_eq_zero_of_lt_zero _ ht₀]
  by_cases ht₁ : 1 ≤ t
  · rw [Paper.parisiCDF_eq_one_of_one_le _ ht₁, Paper.parisiCDF_eq_one_of_one_le _ ht₁]
  obtain ⟨p, hp, hcell, _⟩ := Paper.exists_parisiFinite_right_cell s
    ⟨le_of_not_gt ht₀, lt_of_not_ge ht₁⟩
  rw [Paper.parisiCDF_scheme_cell s hp hcell]
  have hp₀ : p ≠ 0 := by
    intro he
    subst p
    have hright : t < s.q 1 := hcell.2
    change t < affineRestartMeshNode a k 1 at hright
    rw [affineRestartMeshNode_one] at hright
    exact ht₀ hright
  change Paper.parisiCDF (μ.map (affineRestartRound a k hk)) t =
    affineRestartMeshMass μ a k p
  rw [affineRestartMeshMass, ite_eq_right hp₀]
  unfold Paper.parisiCDF
  rw [ProbabilityMeasure.toMeasure_map, Measure.map_apply (measurable_affineRestartRound a k hk)
    (isClosed_le continuous_subtype_val continuous_const).measurableSet]
  congr 2
  ext x
  simp only [mem_preimage, mem_ofPred_eq]
  have hiff : (affineRestartRound a k hk x : ℝ) ≤ t ↔ affineRestartIndex a k hk x ≤ p := by
    change affineRestartMeshNode a k (affineRestartIndex a k hk x) ≤ t ↔ _
    refine ⟨fun h => ?_, fun h => ((affineRestartMeshNode_monotone a k) h).trans hcell.1⟩
    by_contra hnp
    have hs : p + 1 ≤ affineRestartIndex a k hk x := by omega
    exact (not_le.mpr hcell.2) (((affineRestartMeshNode_monotone a k) hs).trans h)
  exact hiff.trans (affineRestartIndex_le_iff a k hk x p)

private theorem affineRestartRound_error (a : Level) (k : ℕ) (hk : 0 < k)
    (x : Level) : |(affineRestartRound a k hk x : ℝ) - (x : ℝ)| ≤ 1 / (k : ℝ) := by
  let p := affineRestartIndex a k hk x
  have hlow := (affineRestartIndex_spec a k hk x).2
  change |affineRestartMeshNode a k p - (x : ℝ)| ≤ 1 / (k : ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
  cases hp : p with
  | zero =>
    rw [show affineRestartIndex a k hk x = 0 from hp, affineRestartMeshNode_zero]
    have hx := x.property.1
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    linarith [show 0 ≤ 1 / (k : ℝ) from by positivity]
  | succ n =>
    have hn : ¬ affineRestartIndex a k hk x ≤ n := by
      change ¬ p ≤ n
      omega
    have hprev := lt_of_not_ge (fun hx : (x : ℝ) ≤ affineRestartMeshNode a k n =>
      hn ((affineRestartIndex_le_iff a k hk x n).2 hx))
    rw [show affineRestartIndex a k hk x = n + 1 from hp]
    exact (sub_le_sub_left hprev.le _).trans (affineRestartMeshNode_step a k hk n)

theorem tendsto_affineRestartScheme (μ : Paper.ParisiMeasure) (a : Level)
    (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) (hk : ∀ n, 0 < K n) :
    Tendsto (fun n => Paper.parisiSchemeMeasure (affineRestartScheme μ a (K n) (hk n)))
      atTop (𝓝 μ) := by
  have hmesh : Tendsto (fun n => 1 / (K n : ℝ)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hK)
  have hround (x : Level) :
      Tendsto (fun n => affineRestartRound a (K n) (hk n) x) atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    have herror : Tendsto
        (fun n => (affineRestartRound a (K n) (hk n) x : ℝ) - (x : ℝ))
        atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by
        simpa only [Real.norm_eq_abs] using (affineRestartRound_error a (K n) (hk n) x)) hmesh
    simpa only [sub_add_cancel, zero_add] using herror.add_const (x : ℝ)
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have he (n : ℕ) :
      (∫ x, f x ∂(Paper.parisiSchemeMeasure (affineRestartScheme μ a (K n) (hk n)) :
        Measure Level)) =
      ∫ x, f (affineRestartRound a (K n) (hk n) x) ∂(μ : Measure Level) := by
    rw [← affineRestartRound_eq_scheme μ a (K n) (hk n), ProbabilityMeasure.toMeasure_map]
    exact integral_map_of_stronglyMeasurable (measurable_affineRestartRound a (K n) (hk n))
      f.continuous.measurable.stronglyMeasurable
  simp_rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => ‖f‖)
  · exact .of_forall fun n => (f.continuous.measurable.comp
      (measurable_affineRestartRound a (K n) (hk n))).aestronglyMeasurable
  · exact .of_forall fun _ => .of_forall fun _ => f.norm_coe_le_norm _
  · exact integrable_const _
  · exact .of_forall fun x => f.continuous.continuousAt.tendsto.comp (hround x)

end SKUpper
