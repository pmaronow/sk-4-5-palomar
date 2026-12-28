module
public import SKUpper.Statements.III.RawPositiveComparisonV2
public import SKUpper.Definitions.Receiving
public import SKUpper.Marked.ContinuationDensityConvergence
public import SKUpper.Assemblies.III.ActiveRowSiteTransfer
import SKUpper.Marked.ComparisonRootGrid
import SKUpper.Statements.III.PhysicalSourceEndpointV3
import FRSB.PotentialMeasureContinuity
import FRSB.CDFMeasureExt
import Paper.ParisiSchemeMeasure
import QuantitativeFollowup.AnisotropicFiniteMeasureAgreement
import QuantitativePaper.VectorMeasureSitePermutationMoments
import QuantitativePaper.VectorBrownianIncrements
import HexagonPaper.EdgeLikelihoodPathKernelEndpoint
import FourPapersCommon.BrownianClockRescaling

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory FourPapersCommon
open QuantitativePaper QuantitativeFollowup SpinGlass.Targets
open scoped BigOperators Topology NNReal ENNReal

namespace SKUpper.W.K_III_2_3_protected_physical_c2bead1e53de

set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

private def affineRestartMeshNode (a : Level) (k p : ℕ) : ℝ :=
  (a : ℝ) * (min (p - 1) k : ℕ) / k +
    (1 - (a : ℝ)) * (min (p - (k + 1)) k : ℕ) / k

private theorem affineRestartMeshNode_monotone (a : Level) (k : ℕ) :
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

private theorem affineRestartMeshNode_top (a : Level) (k : ℕ) (hk : k ≠ 0)
    (p : ℕ) (hp : 2 * k + 1 ≤ p) : affineRestartMeshNode a k p = 1 := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  simp only [affineRestartMeshNode, min_eq_right (show k ≤ p - 1 by omega),
    min_eq_right (show k ≤ p - (k + 1) by omega), mul_div_cancel_right₀ _ hk']
  ring

private theorem affineRestartMeshNode_step (a : Level) (k : ℕ) (hk : 0 < k) (p : ℕ) :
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

private theorem affineRestartMeshNode_tail (a : Level) (k : ℕ) (hk : 0 < k)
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

private def affineRestartMeshMass (μ : Paper.ParisiMeasure) (a : Level) (k p : ℕ) : ℝ :=
  if p = 0 then 0 else Paper.parisiCDF μ (affineRestartMeshNode a k p)

private theorem affineRestartMeshMass_monotone (μ : Paper.ParisiMeasure) (a : Level) (k : ℕ) :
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

private def affineRestartScheme (μ : Paper.ParisiMeasure) (a : Level) (k : ℕ) (hk : 0 < k) :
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

private theorem affineRestartScheme_tail_node (μ : Paper.ParisiMeasure) (a : Level)
    (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j ≤ k) :
    (affineRestartScheme μ a k hk).q (2 * k + 1 - j) = (rowGridLevel a k j : ℝ) :=
  affineRestartMeshNode_tail a k hk j hj

private theorem affineRestartScheme_tail_mass (μ : Paper.ParisiMeasure) (a : Level)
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

private theorem tendsto_affineRestartScheme (μ : Paper.ParisiMeasure) (a : Level)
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

private theorem physicalRowEnergy_eq (D : Trial) (g : Couplings D.N) (x : Fin D.N → ℝ)
    (σ : Configuration D.N) :
    rowEnergy (physicalRow D) g x σ =
      vectorTerminalExponent D.N D.β (oldTime D) (g, 0) (WithLp.toLp 2 x) σ := by
  have ht : 0 ≤ oldTime D := sub_nonneg.mpr D.timeRange.2
  have hcoef : Real.sqrt (D.β ^ 2 * oldTime D / (D.N : ℝ)) =
      D.β * Real.sqrt (oldTime D) / Real.sqrt (D.N : ℝ) := by
    rw [Real.sqrt_div (mul_nonneg (sq_nonneg _) ht), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq D.positiveBeta.le]
  change (∑ i, x i * Paper.spinSign (σ i)) + (∑ e : Edge D.N,
    (Real.sqrt (D.β ^ 2 * oldTime D / (D.N : ℝ)) * g e + 0) *
      Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)) = _
  simp only [hcoef, add_zero, vectorTerminalExponent, energy, Paper.skHamiltonian, zero_mul,
    fieldDot]
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum]
  ring

private theorem map_vectorBrownian_fieldIncrementLaw (n : ℕ) (v : ℝ≥0) :
    (vectorBrownianMeasure n).map (vectorBrownian v) = fieldIncrementLaw n v := by
  let f := fun w : Paper.BrownianSample => Paper.canonicalBrownian v w
  have hm : Measurable f := Paper.measurable_canonicalBrownian v
  have hf : Paper.canonicalBrownianMeasure.map f = gaussianReal 0 v := by
    simpa [f] using (FRSB.hasLaw_scaledBrownian 1 v).map_eq
  have hp := Measure.pi_map_pi
    (μ := fun _ : Fin n => Paper.canonicalBrownianMeasure)
    (f := fun _ => f) (fun _ => hm.aemeasurable)
  simp only [hf] at hp
  rw [fieldIncrementLaw_eq_pi]
  change (Measure.pi (fun _ : Fin n => Paper.canonicalBrownianMeasure)).map
    (WithLp.toLp 2 ∘ (fun (w : VectorBrownianSample n) i => f (w i))) = _
  rw [← hp]
  have hg : Measurable (fun (w : VectorBrownianSample n) (i : Fin n) => f (w i)) :=
    Measurable.of_eval fun i => hm.comp (measurable_pi_apply i)
  exact (Measure.map_map (WithLp.measurable_toLp 2 _) hg).symm

private theorem integral_vectorBrownian_eq_fieldShift {n : ℕ} (c : ℝ) (hc : 0 ≤ c)
    (f : Field n → ℝ) (hf : Continuous f) (x : Field n) :
    (∫ w, f (x + vectorBrownian c.toNNReal w) ∂vectorBrownianMeasure n) =
      ∫ z, f (fieldShift c x z) ∂fieldGaussian n := by
  let F := fun z : Field n => f (x + z)
  have hF : Continuous F := hf.comp (continuous_const.add continuous_id)
  calc
    _ = ∫ z, F z ∂(vectorBrownianMeasure n).map (vectorBrownian c.toNNReal) :=
      (integral_map (measurable_vectorBrownian c.toNNReal).aemeasurable hF.aestronglyMeasurable).symm
    _ = _ := by
      rw [map_vectorBrownian_fieldIncrementLaw, fieldIncrementLaw,
        integral_map (by fun_prop : Measurable
          (fun z : Field n => Real.sqrt (c.toNNReal : ℝ) • z)).aemeasurable
          hF.aestronglyMeasurable]
      simp only [F, fieldShift, Real.coe_toNNReal c hc]

private theorem physicalRowEdgeField_eq (D : Trial) (a b : Level) (x : Fin D.N → ℝ)
    (w : VectorBrownianSample D.N) :
    WithLp.toLp 2 (edgeField (physicalRow D) a x w b) =
      WithLp.toLp 2 x + vectorBrownian
        (fieldSpeed D.β D.ρ * ((b : ℝ) - (a : ℝ))).toNNReal w := by
  have hvar : fieldSpeed D.β D.ρ * (b : ℝ) - fieldSpeed D.β D.ρ * (a : ℝ) =
      fieldSpeed D.β D.ρ * ((b : ℝ) - (a : ℝ)) := by ring
  ext i
  change x i + Paper.canonicalBrownian
        (fieldSpeed D.β D.ρ * (b : ℝ) - fieldSpeed D.β D.ρ * (a : ℝ)).toNNReal (w i) =
      x i + Paper.canonicalBrownian
        (fieldSpeed D.β D.ρ * ((b : ℝ) - (a : ℝ))).toNNReal (w i)
  rw [hvar]

private theorem physicalRowHeat_eq (D : Trial) (a b : Level) (hab : a ≤ b)
    (x : Fin D.N → ℝ) (m : ℝ) (f : Field D.N → ℝ) (hf : Continuous f) :
    (if m = 0 then
      ∫ w, f (WithLp.toLp 2 (edgeField (physicalRow D) a x w b)) ∂vectorBrownianMeasure D.N
    else
      Real.log (∫ w, Real.exp (m * f (WithLp.toLp 2 (edgeField (physicalRow D) a x w b)))
        ∂vectorBrownianMeasure D.N) / m) =
    vectorColeHopfStep (fieldSpeed D.β D.ρ * ((b : ℝ) - (a : ℝ))) m f (WithLp.toLp 2 x) := by
  let c := fieldSpeed D.β D.ρ * ((b : ℝ) - (a : ℝ))
  have hc : 0 ≤ c := mul_nonneg (mul_nonneg (sq_nonneg _) D.timeRange.1) (sub_nonneg.mpr hab)
  simp_rw [physicalRowEdgeField_eq]
  unfold vectorColeHopfStep vectorStepPartition
  by_cases hm : m = 0
  · simp only [ite_eq_left hm]
    exact integral_vectorBrownian_eq_fieldShift c hc f hf _
  · simp only [ite_eq_right hm]
    rw [integral_vectorBrownian_eq_fieldShift c hc (fun z => Real.exp (m * f z))
      (Real.continuous_exp.comp (continuous_const.mul hf))]

private theorem physicalRow_admissible (D : Trial) : AdmissibleRow (physicalRow D) := by
  refine ⟨⟨D.floorRange.1, D.floorRange.2.trans_lt (by norm_num)⟩, D.profile.property,
    fun _ => div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr D.timeRange.2))
      (Nat.cast_nonneg _), ?_⟩
  intro i
  have h : 0 ≤ fieldSpeed D.β D.ρ := mul_nonneg (sq_nonneg _) D.timeRange.1
  refine ⟨mul_zero _, fun a b hab => mul_le_mul_of_nonneg_left hab h, ?_⟩
  exact ⟨_, (lipschitzWith_smul (β := ℝ) (fieldSpeed D.β D.ρ)).comp (LipschitzWith.subtype_val _)⟩

private theorem sourceTimePositive {D : Trial} {K : Constants D.β} {tag : TrialClass}
    (h : sourceTestDomain D K tag) : 0 < D.ρ := by
  have hd := h.2.2.2.2
  cases tag with
  | ordinary => exact hd.2.1
  | hard => exact (hd.1.2.1.trans hd.1.2.2.1).trans_le hd.2.1.1
  | middle => exact ((hd.1.2.1.trans hd.1.2.2.1).trans hd.1.2.2.2.1).trans_le hd.2.1.1

private def offDisorder {n : ℕ} (g : Couplings n) : AnisotropicDisorder n :=
  WithLp.toLp 2 (fun e : AnisotropicCouplingIndex n =>
    if h : e.val.1 < e.val.2 then g ⟨e.val, h⟩ else 0)

@[simp] private theorem offDisorder_compress {n : ℕ} (g : Couplings n) :
    standardSKOffDiagonalCompression (offDisorder g) = (g, 0) := by
  change ((fun e : Edge n => (offDisorder g) ⟨e.val, e.property.le⟩), (0 : ℝ)) = (g, 0)
  suffices h : (fun e : Edge n => (offDisorder g) ⟨e.val, e.property.le⟩) = g by rw [h]
  funext e
  simp [offDisorder, e.property]

private theorem fieldSpeed_eq (D : Trial) : fieldSpeed D.β D.ρ = (1 - oldTime D) * D.β ^ 2 := by
  unfold fieldSpeed oldTime
  ring

private theorem rowGridOrder (a : Level) (k j : ℕ) :
    rowGridLevel a k (j + 1) ≤ rowGridLevel a k j := by
  unfold rowGridLevel
  apply monotone_projIcc
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ j) (sub_nonneg.mpr a.property.2))
    (Nat.cast_nonneg _)) _

private theorem gridPotential_eq_vectorRecursion (D : Trial) (g : Couplings D.N)
    (a : Level) (k : ℕ) (hk : 0 < k) (j : ℕ) (hj : j ≤ k) (x : Fin D.N → ℝ) :
    gridPotential (physicalRow D) g a k j x =
      vectorRecursion (affineRestartScheme D.profile.val a k hk) D.β (oldTime D)
        (g, 0) (j + 1) (WithLp.toLp 2 x) := by
  let s := affineRestartScheme D.profile.val a k hk
  change _ = vectorRecursion s D.β (oldTime D) (g, 0) (j + 1) (WithLp.toLp 2 x)
  induction j generalizing x with
  | zero =>
    have htop : s.q (2 * k + 2) = 1 := s.q_top
    have hprev : s.q (2 * k + 1) = 1 := affineRestartMeshNode_top a k hk.ne' _ le_rfl
    simp only [gridPotential, vectorRecursion, Nat.sub_zero, htop, hprev, sub_self, mul_zero,
      vectorColeHopfStep_zero_variance, vectorTerminalPotential, terminalPotential,
      terminalPartition, physicalRowEnergy_eq]
  | succ j ih =>
    let u := rowGridLevel a k (j + 1)
    let v := rowGridLevel a k j
    let m := Paper.parisiCDF D.profile.val u
    let F := vectorRecursion s D.β (oldTime D) (g, 0) (j + 1)
    have hF : Continuous F := (vectorRecursion_lipschitz _ _ _ _ _).continuous
    change (if m = 0 then
        ∫ w, gridPotential (physicalRow D) g a k j (edgeField (physicalRow D) u x w v)
          ∂vectorBrownianMeasure D.N else
        Real.log (∫ w, Real.exp (m * gridPotential (physicalRow D) g a k j
          (edgeField (physicalRow D) u x w v)) ∂vectorBrownianMeasure D.N) / m) = _
    simp_rw [ih (Nat.le_of_succ_le hj)]
    rw [physicalRowHeat_eq D u v (rowGridOrder a k j) x m F hF]
    have hv : s.q (2 * k + 2 - (j + 1)) = (v : ℝ) := by
      rw [show 2 * k + 2 - (j + 1) = 2 * k + 1 - j by omega]
      exact affineRestartScheme_tail_node _ _ _ _ _ (Nat.le_of_succ_le hj)
    have hu : s.q (2 * k + 1 - (j + 1)) = (u : ℝ) :=
      affineRestartScheme_tail_node _ _ _ _ _ hj
    have hm : s.m (2 * k + 1 - (j + 1)) = m := by
      rw [show 2 * k + 1 - (j + 1) = 2 * k - j by omega]
      exact affineRestartScheme_tail_mass _ _ _ _ _ hj
    rw [vectorRecursion, hv, hu, hm, fieldSpeed_eq]
    congr 1
    ring

private theorem gridPotential_eq_finiteTail (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings D.N) (a : Level) (k : ℕ) (hk : 0 < k) (x : Fin D.N → ℝ) :
    gridPotential (physicalRow D) g a k k x =
      vectorMeasureTailPotential (Paper.parisiSchemeMeasure
        (affineRestartScheme D.profile.val a k hk)) D.β (oldTime D) a (g, 0) (WithLp.toLp 2 x) := by
  let s := affineRestartScheme D.profile.val a k hk
  let R := standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne'
    (sub_lt_self 1 hρ)
  let z := anisotropicParameterPoint (offDisorder g) (WithLp.toLp 2 x)
  have ha : rowGridLevel a k k = a := by
    unfold rowGridLevel
    rw [mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hk.ne'), sub_sub_cancel]
    exact projIcc_val _ a
  have hnode : s.q (2*k + 2 - (k+1)) = (a : ℝ) := by
    rw [show 2*k + 2 - (k+1) = 2*k + 1 - k by omega]
    exact (affineRestartScheme_tail_node _ _ _ _ _ le_rfl).trans (congrArg Subtype.val ha)
  have hEq : anisotropicMeasureTailPotential R (Paper.parisiSchemeMeasure s) a z =
      vectorMeasureTailPotential (Paper.parisiSchemeMeasure s) D.β (oldTime D)
        a (g, 0) (WithLp.toLp 2 x) := by
    simpa only [offDisorder_compress] using
      standardSKOffDiagonalMeasureTailPotential (Paper.parisiSchemeMeasure s)
        D.β (oldTime D) D.positiveBeta.ne' (sub_lt_self 1 hρ) a (offDisorder g) (WithLp.toLp 2 x)
  rw [← hEq, anisotropicMeasureTailPotential_scheme_eq_finite,
    anisotropicTailRecursion_constant_suffix R s a (k+1) (by omega) hnode.le
      (by omega) le_rfl,
    anisotropicTailRecursion_prefix_of_le R s a (by omega) hnode.ge,
    gridPotential_eq_vectorRecursion D g a k hk k le_rfl]
  simpa only [offDisorder_compress] using
    (standardSKOffDiagonalFinitePotential s D.β (oldTime D) D.positiveBeta.ne'
      (sub_lt_self 1 hρ) (k+1) (by omega) (offDisorder g) (WithLp.toLp 2 x)).symm

private theorem rowPotential_eq_native (D : Trial) (hρ : 0 < D.ρ)
    (g : Couplings D.N) (a : Level) (x : Fin D.N → ℝ) :
    rowPotential (physicalRow D) g a x =
      vectorMeasureTailPotential D.profile.val D.β (oldTime D) a (g, 0) (WithLp.toLp 2 x) := by
  let K : ℕ → ℕ := fun j => 2 ^ j
  have hk (j : ℕ) : 0 < K j := pow_pos (by decide) j
  have hK : Tendsto K atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by decide)
  let P := fun j => Paper.parisiSchemeMeasure (affineRestartScheme D.profile.val a (K j) (hk j))
  have hP : Tendsto P atTop (𝓝 D.profile.val) :=
    tendsto_affineRestartScheme D.profile.val a K hK hk
  have hCDF := (FRSB.tendsto_parisiCDFDistance_of_tendsto hP).const_mul
    ((D.N : ℝ) * ((1 - oldTime D) * D.β ^ 2))
  have hlim : Tendsto
      (fun j => vectorMeasureTailPotential (P j) D.β (oldTime D) a (g, 0) (WithLp.toLp 2 x))
      atTop (𝓝 (vectorMeasureTailPotential D.profile.val D.β (oldTime D) a (g, 0)
        (WithLp.toLp 2 x))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) ?_ (by simpa only [mul_zero] using hCDF)
    intro j
    rw [Real.norm_eq_abs]
    exact vectorMeasureTailPotential_CDFDistance_abs_sub_le (P j) D.profile.val
      D.β (oldTime D) a (oldTimeBound D) a.property (g, 0) (WithLp.toLp 2 x)
  unfold rowPotential
  exact (hlim.congr (fun j => (gridPotential_eq_finiteTail D hρ g a (K j) (hk j) x).symm)).limUnder_eq

private theorem rowRoot_eq_native (D : Trial) (hρ : 0 < D.ρ) :
    rowRoot (physicalRow D) = vectorOffDiagonalOuterLaw D.profile.val D.β (oldTime D) D.s := by
  have h (g : Couplings D.N) : rowPotential (physicalRow D) g 0 0 =
      vectorMeasurePotential D.profile.val D.β (oldTime D) (g, 0) 0 := by
    simpa only [show ((0 : Level) : ℝ) = 0 from rfl, WithLp.toLp_zero,
      vectorMeasureTailPotential_zero _ _ _ (oldTimeBound D)] using rowPotential_eq_native D hρ g 0 0
  unfold rowRoot rootNormalizer vectorOffDiagonalOuterLaw Measure.tilted
  simp only [physicalRow]
  simp_rw [← show ∀ g, rowPotential (physicalRow D) g 0 0 =
    vectorMeasurePotential D.profile.val D.β (oldTime D) (g, 0) 0 from h]
  rfl

private theorem rowGibbs_eq_native (D : Trial) (g : Couplings D.N) (x : Fin D.N → ℝ) :
    rowGibbs (physicalRow D) g x = terminalLaw
      (vectorTerminalExponent D.N D.β (oldTime D) (g, 0) (WithLp.toLp 2 x)) := by
  apply Measure.ext_of_singleton
  intro σ
  rw [rowGibbs, withDensity_apply _ (measurableSet_singleton σ), terminalLaw,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton σ)]
  simp only [Measure.restrict_singleton, Measure.count_singleton, one_smul, lintegral_dirac,
    terminalPMF, PMF.ofFintype_apply, terminalWeight, terminalPartition, physicalRowEnergy_eq]

open HexagonPaper

private def nativeModel (D : Trial) (hρ : 0 < D.ρ) : AnisotropicSpinModel D.N :=
  standardSKOffDiagonalModel D.N D.β (oldTime D) D.positiveBeta.ne' (sub_lt_self 1 hρ)

private theorem nativeVariance (D : Trial) (hρ : 0 < D.ρ) (i : Fin D.N) :
    (nativeModel D hρ).variance i = fieldSpeed D.β D.ρ := (fieldSpeed_eq D).symm

private def elapsedClockFor (a b : Level) : C(Level, ℝ≥0) :=
  ⟨fun r => (min (r : ℝ) (b : ℝ) - (a : ℝ)).toNNReal,
    continuous_real_toNNReal.comp ((continuous_subtype_val.min continuous_const).sub continuous_const)⟩

private def physicalClockFor (a b : Level) (v : ℝ) : C(Level, ℝ≥0) :=
  ⟨fun r => (v * (min (r : ℝ) (b : ℝ) - (a : ℝ))).toNNReal,
    continuous_real_toNNReal.comp (continuous_const.mul
      ((continuous_subtype_val.min continuous_const).sub continuous_const))⟩

private theorem physicalClock_rescale (a b : Level) {v : ℝ} (hv : 0 < v) (r : Level) :
    physicalClockFor a b v r / ((Real.sqrt v)^2).toNNReal = elapsedClockFor a b r := by
  change (v * _).toNNReal / ((Real.sqrt v)^2).toNNReal = _
  rw [Real.sq_sqrt hv.le, Real.toNNReal_mul hv.le, mul_comm,
    mul_div_cancel_right₀ _ (Real.toNNReal_pos.mpr hv).ne']
  rfl

private def parameterPath {n : ℕ} (g : AnisotropicDisorder n) (x : Fin n → ℝ)
    (w : Fin n → C(Level, ℝ)) : C(Level, AnisotropicParameter n) :=
  ⟨fun r => anisotropicDisorderInjection n g +
    anisotropicFieldInjection n (WithLp.toLp 2 (fun i => x i + w i r)), by
      have hw : Continuous (fun r : Level => fun i => x i + w i r) :=
        continuous_pi fun i => continuous_const.add (w i).continuous
      exact continuous_const.add ((anisotropicFieldInjection n).continuous.comp
        ((PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp hw))⟩

private theorem measurable_parameterPath {n : ℕ} (g : AnisotropicDisorder n) (x : Fin n → ℝ) :
    Measurable (parameterPath g x) := by
  rw [ProbabilityTheory.ContinuousMap.measurable_iff_eval]
  intro r
  have hw : Measurable (fun w : Fin n → C(Level, ℝ) => fun i => x i + w i r) :=
    Measurable.of_eval fun i => measurable_const.add
      ((ContinuousMap.measurable_eval r).comp (measurable_pi_apply i))
  exact measurable_const.add ((anisotropicFieldInjection n).measurable.comp
    ((WithLp.measurable_toLp 2 _).comp hw))

private def physicalParameterPath (D : Trial) (g : Couplings D.N) (a b : Level)
    (x : Fin D.N → ℝ) (w : VectorBrownianSample D.N) : C(Level, AnisotropicParameter D.N) :=
  parameterPath (offDisorder g) x
    (fun i => clockBrownianPath (physicalClockFor a b (fieldSpeed D.β D.ρ)) (w i))

private theorem measurable_physicalParameterPath (D : Trial) (g : Couplings D.N) (a b : Level)
    (x : Fin D.N → ℝ) : Measurable (physicalParameterPath D g a b x) :=
  (measurable_parameterPath (offDisorder g) x).comp
    (Measurable.of_eval fun i => (measurable_clockBrownianPath _).comp (measurable_pi_apply i))

private theorem physicalParameterPath_at (D : Trial) (g : Couplings D.N) (a b : Level)
    (x : Fin D.N → ℝ) (w : VectorBrownianSample D.N) {r : Level} (hr : r ≤ b) :
    physicalParameterPath D g a b x w r =
      anisotropicParameterPoint (offDisorder g)
        (WithLp.toLp 2 (edgeField (physicalRow D) a x w r)) := by
  rw [physicalRowEdgeField_eq]
  have he (y : Field D.N) : anisotropicDisorderInjection D.N (offDisorder g) +
      anisotropicFieldInjection D.N y = anisotropicParameterPoint (offDisorder g) y := by
    ext j
    cases j <;> simp [anisotropicDisorderInjection, anisotropicFieldInjection, anisotropicParameterPoint]
  change anisotropicDisorderInjection D.N (offDisorder g) + anisotropicFieldInjection D.N
    (WithLp.toLp 2 _) = _
  rw [he]
  congr 1
  ext i
  change x i + Paper.canonicalBrownian
    (fieldSpeed D.β D.ρ * (min (r : ℝ) (b : ℝ) - (a : ℝ))).toNNReal (w i) = _
  rw [min_eq_left (show (r : ℝ) ≤ (b : ℝ) from hr)]
  rfl

private theorem physicalParameterPath_law (D : Trial) (hρ : 0 < D.ρ) (g : Couplings D.N)
    (a b : Level) (x : Field D.N) :
    (vectorBrownianMeasure D.N).map
        (physicalParameterPath D g a b (WithLp.ofLp (anisotropicNoiseMap (nativeModel D hρ) x))) =
      edgeReferencePathKernel (nativeModel D hρ) a b (offDisorder g, x) := by
  let R := nativeModel D hρ
  let g' := offDisorder g
  let x₀ := WithLp.ofLp (anisotropicNoiseMap R x)
  let v := fieldSpeed D.β D.ρ
  have hv : 0 < v := mul_pos (sq_pos_of_ne_zero D.positiveBeta.ne') hρ
  let retimed := clockBrownianPath (physicalClockFor a b v)
  let scaled := rescaledClockBrownianPath (Real.sqrt v) (physicalClockFor a b v)
  let f := fun w : VectorBrownianSample D.N => fun i => retimed (w i)
  let f' := fun w : VectorBrownianSample D.N => fun i => scaled (w i)
  have hf : Measurable f := Measurable.of_eval fun i =>
    (measurable_clockBrownianPath _).comp (measurable_pi_apply i)
  have hf' : Measurable f' := Measurable.of_eval fun i =>
    (measurable_rescaledClockBrownianPath _ _).comp (measurable_pi_apply i)
  have hLaw : (vectorBrownianMeasure D.N).map f = (vectorBrownianMeasure D.N).map f' := by
    change (Measure.pi _).map _ = (Measure.pi _).map _
    rw [Measure.pi_map_pi (fun i => (measurable_clockBrownianPath _).aemeasurable),
      Measure.pi_map_pi (fun i => (measurable_rescaledClockBrownianPath _ _).aemeasurable)]
    exact congrArg Measure.pi (funext fun _ =>
      clockBrownianPath_rescaling_law _ (Real.sqrt_ne_zero'.mpr hv) _)
  have hReference (w : VectorDisorderBrownianSample D.N) :
      edgeStoppedReferencePath R g' a b x w = parameterPath g' x₀ (f' w.2) := by
    ext r j
    change (anisotropicDisorderInjection D.N g' + anisotropicUnitInput R x +
      anisotropicUnitInput R (disorderVectorBrownian (elapsedClockFor a b r) w)) j =
      (anisotropicDisorderInjection D.N g' +
        anisotropicFieldInjection D.N (WithLp.toLp 2 (fun i => x₀ i + scaled (w.2 i) r))) j
    cases j with
    | inl j =>
      simp [anisotropicDisorderInjection, anisotropicUnitInput, anisotropicFieldInjection]
    | inr i =>
      have hDisorder : anisotropicDisorderInjection D.N g' (Sum.inr i) = 0 := rfl
      have hField (u : Field D.N) : anisotropicFieldInjection D.N u (Sum.inr i) = u i := rfl
      simp only [PiLp.add_apply, hDisorder, zero_add,
        anisotropicUnitInput, ContinuousLinearMap.comp_apply, hField, anisotropicNoiseMap_apply,
        disorderVectorBrownian, vectorBrownian_apply]
      change Real.sqrt (R.variance i) * x i + Real.sqrt (R.variance i) *
        Paper.canonicalBrownian (elapsedClockFor a b r) (w.2 i) =
        Real.sqrt (R.variance i) * x i + Real.sqrt v * Paper.canonicalBrownian
          (physicalClockFor a b v r / ((Real.sqrt v)^2).toNNReal) (w.2 i)
      rw [physicalClock_rescale a b hv, show R.variance i = v from nativeVariance D hρ i]
  rw [edgeReferencePathKernel_apply, funext hReference]
  have hparam := measurable_parameterPath g' x₀
  change (vectorBrownianMeasure D.N).map (parameterPath g' x₀ ∘ f) =
    (vectorDisorderBrownianMeasure D.N).map ((parameterPath g' x₀ ∘ f') ∘ Prod.snd)
  rw [← Measure.map_map hparam hf, hLaw, Measure.map_map hparam hf',
    ← Measure.map_map (hparam.comp hf') measurable_snd,
    (hasLaw_vectorBrownian_samples_with_disorder D.N).map_eq]

private theorem anisotropicTail_eq_row (D : Trial) (hρ : 0 < D.ρ) (g : Couplings D.N)
    (q : Level) (x : Fin D.N → ℝ) :
    anisotropicMeasureTailPotential (nativeModel D hρ) D.profile.val q
      (anisotropicParameterPoint (offDisorder g) (WithLp.toLp 2 x)) =
        rowPotential (physicalRow D) g q x := by
  rw [rowPotential_eq_native D hρ]
  simpa only [offDisorder_compress, nativeModel] using
    standardSKOffDiagonalMeasureTailPotential D.profile.val D.β (oldTime D)
      D.positiveBeta.ne' (sub_lt_self 1 hρ) q (offDisorder g) (WithLp.toLp 2 x)

private theorem physicalParameterPath_weighted (D : Trial) (hρ : 0 < D.ρ) (g : Couplings D.N)
    (a b : Level) (hab : a < b) (x : Field D.N) :
    (freshEdge (physicalRow D) g a b (WithLp.ofLp (anisotropicNoiseMap (nativeModel D hρ) x))).map
        (physicalParameterPath D g a b (WithLp.ofLp (anisotropicNoiseMap (nativeModel D hρ) x))) =
      edgePhysicalPathKernel (nativeModel D hρ) D.profile.val a b (offDisorder g, x) := by
  let R := nativeModel D hρ
  let x₀ := WithLp.ofLp (anisotropicNoiseMap R x)
  let X := physicalParameterPath D g a b x₀
  let A := edgePrintedLikelihood R D.profile.val D.s a b
  have hs : D.s ∈ Icc (0 : ℝ) 1 := ⟨D.floorRange.1.le, D.floorRange.2.trans (by norm_num)⟩
  have hA : Measurable A := by
    rw [show A = edgeStoppedLikelihood R D.profile.val a b from
      (funext (edgeStoppedLikelihood_eq_printed_free_endpoints
        R D.profile.val D.s hs D.profile.property a b hab)).symm]
    exact measurable_edgeStoppedLikelihood_path R D.profile.val a b
  have hAt (w : VectorBrownianSample D.N) {r : Level} (hr : r ≤ b) :
      anisotropicMeasureTailPotential R D.profile.val r (X w r) =
        rowPotential (physicalRow D) g r (edgeField (physicalRow D) a x₀ w r) := by
    rw [physicalParameterPath_at D g a b x₀ w hr, anisotropicTail_eq_row D hρ]
  have hdensity : freshEdge (physicalRow D) g a b x₀ =
      (vectorBrownianMeasure D.N).withDensity (fun w => A (X w)) := by
    unfold freshEdge
    apply congrArg ((vectorBrownianMeasure D.N).withDensity)
    funext w
    have hInt : (∫ r in Ioo a b, anisotropicMeasureTailPotential R D.profile.val r (X w r)
        ∂freeMeasure D) =
        ∫ r in Ioo a b, rowPotential (physicalRow D) g r (edgeField (physicalRow D) a x₀ w r)
          ∂freeMeasure D :=
      setIntegral_congr_fun measurableSet_Ioo (fun r hr => hAt w hr.2.le)
    simp only [A, edgePrintedLikelihood, edgeLeftCDF, physicalRow, ite_eq_right hab.ne] at *
    change _ = ENNReal.ofReal (Real.exp (edgeLeftCDF D.profile.val b *
      anisotropicMeasureTailPotential R D.profile.val b (X w b) -
      Paper.parisiCDF D.profile.val a * anisotropicMeasureTailPotential R D.profile.val a (X w a) -
      ∫ r in Ioo a b, anisotropicMeasureTailPotential R D.profile.val r (X w r) ∂freeMeasure D))
    rw [hAt w le_rfl, hAt w hab.le, hInt, edgeField_self]
    rfl
  change (freshEdge (physicalRow D) g a b x₀).map X = _
  rw [hdensity, map_withDensity_pullback _ _ (measurable_physicalParameterPath D g a b x₀) _ hA,
    physicalParameterPath_law D hρ, edgePhysicalPathKernel_apply, edgeReferencePathKernel_apply]
  exact (edge_continuous_path_likelihood_printed R D.profile.val D.s hs D.profile.property
    (offDisorder g) a b hab x).symm

private theorem physicalEdge_eq_native (D : Trial) (hρ : 0 < D.ρ) (g : Couplings D.N)
    (a b : Level) (hab : a ≤ b) (x : Fin D.N → ℝ) :
    edgeEndpoint (physicalRow D) g a b x =
      (vectorWienerMeasure D.N).map (physicalNativeEdgeField D g a b x) := by
  rcases hab.lt_or_eq with hab | he
  · let R := nativeModel D hρ
    let entry := (offDisorder g, anisotropicInverseNoiseMap R (WithLp.toLp 2 x))
    let out := fun z : AnisotropicObservationState D.N => WithLp.ofLp (anisotropicNoiseMap R z.2)
    have hentry : WithLp.ofLp (anisotropicNoiseMap R entry.2) = x := by
      rw [anisotropicNoiseMap_inverseNoise, WithLp.ofLp_toLp]
    have hPath := physicalParameterPath_weighted D hρ g a b hab entry.2
    change (freshEdge (physicalRow D) g a b (WithLp.ofLp (anisotropicNoiseMap R entry.2))).map
      (physicalParameterPath D g a b (WithLp.ofLp (anisotropicNoiseMap R entry.2))) =
      edgePhysicalPathKernel R D.profile.val a b entry at hPath
    rw [hentry] at hPath
    have hOut : Measurable out :=
      (WithLp.measurable_ofLp 2 _).comp ((anisotropicNoiseMap R).measurable.comp measurable_snd)
    have hRead := hOut.comp (measurable_edgePathEndpoint R b)
    have hp := congrArg (fun (P : Measure C(Level, AnisotropicParameter D.N)) =>
      P.map (out ∘ edgePathEndpoint R b)) hPath
    rw [Measure.map_map hRead (measurable_physicalParameterPath D g a b x),
      ← Measure.map_map hOut (measurable_edgePathEndpoint R b)] at hp
    have hN := congrArg (fun (k : Kernel (AnisotropicObservationState D.N)
      (AnisotropicObservationState D.N)) => k entry)
      (edgePhysicalPathKernel_endpoint_native R D.profile.val a b hab.le)
    rw [Kernel.map_apply _ (measurable_edgePathEndpoint R b)] at hN
    rw [hN, anisotropicObservationTransition_apply] at hp
    have hAdv : Measurable (fun W : VectorWienerPath D.N =>
        anisotropicObservationNoiseAdvance R D.profile.val a b (entry, W)) :=
      (measurable_anisotropicObservationNoiseAdvance R D.profile.val a b).comp measurable_prodMk_left
    change _ = ((vectorWienerMeasure D.N).map
      (fun W => anisotropicObservationNoiseAdvance R D.profile.val a b (entry, W))).map out at hp
    rw [Measure.map_map hOut hAdv] at hp
    have hleft (w : VectorBrownianSample D.N) :
        out (edgePathEndpoint R b (physicalParameterPath D g a b x w)) =
          edgeField (physicalRow D) a x w b := by
      dsimp only [out, edgePathEndpoint]
      rw [physicalParameterPath_at D g a b x w le_rfl]
      change WithLp.ofLp (anisotropicNoiseMap R
        (anisotropicInverseNoiseMap R (WithLp.toLp 2 (edgeField (physicalRow D) a x w b)))) = _
      rw [anisotropicNoiseMap_inverseNoise, WithLp.ofLp_toLp]
    have hright (W : VectorWienerPath D.N) :
        out (anisotropicObservationNoiseAdvance R D.profile.val a b (entry, W)) =
          physicalNativeEdgeField D g a b x W := by
      have hH : (b : ℝ) - (a : ℝ) ∈ Icc (0 : ℝ) (vectorRestartHorizon a) := by
        rw [vectorRestartHorizon, Real.coe_toNNReal _ (sub_nonneg.mpr a.property.2)]
        exact ⟨sub_nonneg.mpr hab.le, sub_le_sub_right b.property.2 _⟩
      have he := standardSKOffDiagonalRestartNoiseState D.profile.val D.β (oldTime D)
        D.positiveBeta.ne' (sub_lt_self 1 hρ) a entry.1 entry.2 W _ hH
      change anisotropicNoiseMap R
        (anisotropicRestartNoiseStatePath R D.profile.val a (entry, W) ((b : ℝ) - (a : ℝ))) =
        vectorNoiseRestartStatePath _ _ a
          ((standardSKOffDiagonalCompression (offDisorder g), anisotropicNoiseMap R entry.2), W)
          ((b : ℝ) - (a : ℝ)) at he
      rw [offDisorder_compress, anisotropicNoiseMap_inverseNoise] at he
      exact congrArg WithLp.ofLp he
    simpa only [Function.comp_def, hleft, hright, edgeEndpoint] using hp
  · subst b
    rw [Marked.edgeEndpoint_self]
    have hf (W : VectorWienerPath D.N) : physicalNativeEdgeField D g a a x W = x := by
      let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
      let σ := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
      have e := vectorNoiseStatePath_equation (vectorTimeShiftDriftData d (a : ℝ).toNNReal) σ
        (vectorRestartHorizon a) (((g, 0), WithLp.toLp 2 x), W) 0
        ⟨le_rfl, NNReal.zero_le_coe⟩
      simpa [physicalNativeEdgeField, d, σ, vectorNoiseRestartStatePath] using congrArg WithLp.ofLp e
    rw [funext hf, Measure.map_const]
    simp

private theorem measurable_nativeEdge (D : Trial) (g : Couplings D.N) (a b : Level)
    (x : Fin D.N → ℝ) : Measurable (physicalNativeEdgeField D g a b x) :=
  (WithLp.measurable_ofLp 2 _).comp
    ((measurable_uncurry_vectorNoiseRestartStatePath _ _ a).comp
      (measurable_const.prodMk (measurable_const.prodMk measurable_id)))

private theorem physicalFresh_probability (D : Trial) (hρ : 0 < D.ρ) (g : Couplings D.N)
    (a b : Level) (hab : a ≤ b) (x : Fin D.N → ℝ) :
    IsProbabilityMeasure (freshEdge (physicalRow D) g a b x) := by
  have hm : Measurable (fun w : VectorBrownianSample D.N => edgeField (physicalRow D) a x w b) :=
    (measurable_edgeField_fixed (physicalRow D) a b).comp (measurable_const.prodMk measurable_id)
  apply (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mp
  change IsProbabilityMeasure (edgeEndpoint (physicalRow D) g a b x)
  rw [physicalEdge_eq_native D hρ g a b hab x]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_nativeEdge D g a b x).aemeasurable).2 inferInstance

private theorem physicalClock_measurable (D : Trial) (i : Fin D.N) :
    Measurable ((physicalRow D).clock i) :=
  ((physicalRow_admissible D).2.2.2 i).2.1.measurable

private def edgeNoiseKernel {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Kernel (RowEntrance m) (VectorBrownianSample m) :=
  (rowStieltjesKernel R).comap (fun z => (z.1, a, b, z.2)) (by fun_prop)

private instance {m : ℕ} (R : CascadeRow m) (a b : Level) :
    IsSFiniteKernel (edgeNoiseKernel R a b) := by
  unfold edgeNoiseKernel
  infer_instance

private theorem edgeNoiseKernel_apply {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Measurable (R.clock i)) (a b : Level) (z : RowEntrance m) :
    edgeNoiseKernel R a b z = freshEdge R z.1 a b z.2 := by
  rw [edgeNoiseKernel, Kernel.comap_apply, rowStieltjesKernel_apply R hc
    (Marked.measurable_rowPotential R hc)]

private def advanceKernel {m : ℕ} (R : CascadeRow m) (a b : Level) :
    Kernel (RowEntrance m) (RowEntrance m) :=
  (Kernel.id ×ₖ edgeNoiseKernel R a b).map (advanceRowEntrance R a b)

private instance {m : ℕ} (R : CascadeRow m) (a b : Level) :
    IsSFiniteKernel (advanceKernel R a b) := by
  unfold advanceKernel
  infer_instance

private theorem advanceKernel_apply {m : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Measurable (R.clock i)) (a b : Level) (z : RowEntrance m) :
    advanceKernel R a b z = (edgeEndpoint R z.1 a b z.2).map (Prod.mk z.1) := by
  have hm : Measurable (fun w : VectorBrownianSample m => edgeField R a z.2 w b) :=
    (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)
  rw [advanceKernel, Kernel.map_apply _ (measurable_advanceRowEntrance _ _ _), edgeEndpoint,
    Measure.map_map measurable_prodMk_left hm]
  ext s hs
  rw [Measure.map_apply (measurable_advanceRowEntrance _ _ _) hs,
    Kernel.id_prod_apply' _ _ ((measurable_advanceRowEntrance R a b) hs),
    edgeNoiseKernel_apply R hc, Measure.map_apply (measurable_prodMk_left.comp hm) hs]
  rfl

private theorem advanceKernel_markov (D : Trial) (hρ : 0 < D.ρ)
    (a b : Level) (hab : a ≤ b) : IsMarkovKernel (advanceKernel (physicalRow D) a b) := by
  constructor
  intro z
  rw [advanceKernel_apply _ (physicalClock_measurable D), edgeEndpoint]
  letI := physicalFresh_probability D hρ z.1 a b hab z.2
  have hm : Measurable (fun w : VectorBrownianSample D.N => edgeField (physicalRow D) a z.2 w b) :=
    (measurable_edgeField_fixed (physicalRow D) a b).comp (measurable_const.prodMk measurable_id)
  have hprob := (Measure.isProbabilityMeasure_map_iff
    (μ := freshEdge (physicalRow D) z.1 a b z.2) hm.aemeasurable).2 inferInstance
  exact (Measure.isProbabilityMeasure_map_iff measurable_prodMk_left.aemeasurable).2 hprob

private theorem map_bind_of_measurable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (F : A → Measure B) (hF : Measurable F)
    (f : B → C) (hf : Measurable f) :
    (μ.bind F).map f = μ.bind (fun a => (F a).map f) := by
  unfold Measure.bind
  rw [← Measure.join_map_map hf, Measure.map_map (Measure.measurable_map _ hf) hF]
  rfl

private theorem bind_map_of_measurable {A B C : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] (μ : Measure A) (f : A → B) (hf : Measurable f)
    (F : B → Measure C) (hF : Measurable F) :
    (μ.map f).bind F = μ.bind (F ∘ f) := by
  unfold Measure.bind
  rw [Measure.map_map hF hf]

private theorem advanceKernel_comp (semigroup : RowSemigroupStatement) (D : Trial)
    (a b c : Level) (hab : a ≤ b) (hbc : b ≤ c) :
    advanceKernel (physicalRow D) b c ∘ₖ advanceKernel (physicalRow D) a b =
      advanceKernel (physicalRow D) a c := by
  let R := physicalRow D
  let hc := physicalClock_measurable D
  ext z : 1
  rw [Kernel.comp_apply, advanceKernel_apply R hc, advanceKernel_apply R hc,
    bind_map_of_measurable _ _ measurable_prodMk_left _ (advanceKernel R b c).measurable]
  have he : (advanceKernel R b c) ∘ Prod.mk z.1 =
      fun x => (edgeEndpoint R z.1 b c x).map (Prod.mk z.1) :=
    funext fun x => advanceKernel_apply R hc b c (z.1, x)
  rw [he]
  have hMeas : Measurable (edgeEndpoint R z.1 b c) :=
    (Marked.measurable_edgeEndpoint R hc).comp
      (show Measurable (fun x : Fin D.N → ℝ => (z.1, b, c, x)) by fun_prop)
  rw [← map_bind_of_measurable _ _ hMeas _ measurable_prodMk_left,
    (semigroup D.N R (physicalRow_admissible D) z.1 a b c z.2 hab hbc).2]

private def terminalArm (D : Trial) (p : Level) :
    Kernel (RowEntrance D.N) (Configuration D.N) :=
  rowGibbsKernel (physicalRow D) ∘ₖ advanceKernel (physicalRow D) p 1

private theorem terminalArm_markov (D : Trial) (hρ : 0 < D.ρ) (p : Level) :
    IsMarkovKernel (terminalArm D p) := by
  letI := advanceKernel_markov D hρ p 1 p.property.2
  unfold terminalArm
  infer_instance

private theorem terminalArm_native (D : Trial) (hρ : 0 < D.ρ) (p : Level)
    (z : RowEntrance D.N) : terminalArm D p z = physicalNativeForkArm D p z := by
  let R := physicalRow D
  rw [terminalArm, Kernel.comp_apply, advanceKernel_apply R (physicalClock_measurable D),
    bind_map_of_measurable _ _ measurable_prodMk_left _ (rowGibbsKernel R).measurable,
    physicalEdge_eq_native D hρ z.1 p 1 p.property.2 z.2,
    bind_map_of_measurable _ _ (measurable_nativeEdge D z.1 p 1 z.2) _
      ((rowGibbsKernel R).measurable.comp measurable_prodMk_left),
    physicalNativeForkArm, Kernel.comap_apply, cavityVectorEndpointSpinKernel, Kernel.comp_apply,
    independentNoiseKernel_apply _ _
      (measurable_cavityVectorEndpointAdvance D.profile.val D.β (oldTime D) (oldTimeBound D) p)]
  have hStart : Measurable (fun W : VectorWienerPath D.N =>
      cavityVectorEndpointAdvance D.profile.val D.β (oldTime D) (oldTimeBound D) p
        (((z.1, 0), WithLp.toLp 2 z.2), W)) :=
    (measurable_cavityVectorEndpointAdvance D.profile.val D.β (oldTime D)
      (oldTimeBound D) p).comp measurable_prodMk_left
  rw [bind_map_of_measurable _ _ hStart _ (terminalSpinKernel _ _).measurable]
  congr 1
  funext W
  rw [Function.comp_apply, Function.comp_apply, rowGibbsKernel_apply, rowGibbs_eq_native]
  simp only [physicalNativeEdgeField, cavityVectorEndpointAdvance, WithLp.toLp_ofLp]
  rfl

open FiniteTerminalGenealogy

private def spinTree {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) {j : ℕ}
    (T : FiniteTerminalGenealogy j) :
    Kernel (RowEntrance m) (FiniteCascadeGenealogy.Samples (Configuration m) T.asGenealogy) :=
  (rowRecordKernel R q (rowScheduleKernel R q) T).map (spins T)

private instance {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) {j : ℕ}
    (T : FiniteTerminalGenealogy j) : IsSFiniteKernel (spinTree R q T) := by
  letI := rowRecordKernel_sfinite R q (rowScheduleKernel R q) (fun _ => inferInstance) T
  unfold spinTree
  infer_instance

private theorem spinTree_leaf {m : ℕ} (R : CascadeRow m) (q : ℕ → Level) :
    spinTree R q .leaf = rowGibbsKernel R := by
  rw [spinTree, rowRecordKernel, spins, Kernel.map_id]

private theorem spinTree_fork {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level)
    (S T : FiniteTerminalGenealogy j) :
    spinTree R q (.fork S T) = spinTree R q S ×ₖ spinTree R q T := by
  letI := rowRecordKernel_sfinite R q (rowScheduleKernel R q) (fun _ => inferInstance) S
  letI := rowRecordKernel_sfinite R q (rowScheduleKernel R q) (fun _ => inferInstance) T
  rw [spinTree, rowRecordKernel, spins, ← Kernel.map_prod_map _ _ (measurable_spins S) (measurable_spins T)]
  rfl

private theorem spinTree_advance {m j : ℕ} (R : CascadeRow m)
    (hc : ∀ i, Measurable (R.clock i)) (q : ℕ → Level) (T : FiniteTerminalGenealogy j) :
    spinTree R q (.advance T) =
      spinTree R q T ∘ₖ advanceKernel R (q (j+1)) (q j) := by
  let κ := rowRecordKernel R q (rowScheduleKernel R q) T
  letI : IsSFiniteKernel κ := rowRecordKernel_sfinite R q (rowScheduleKernel R q)
    (fun _ => inferInstance) T
  let a := q (j+1)
  let b := q j
  let A := advanceRowEntrance R a b
  let σ := spins (E := VectorBrownianSample m) (S := Configuration m) T
  have hσ := measurable_spins (E := VectorBrownianSample m) (S := Configuration m) T
  have hsch : rowScheduleKernel R q j = edgeNoiseKernel R a b := rfl
  ext z s hs
  rw [spinTree, Kernel.map_apply _ (measurable_spins (.advance T)), rowRecordKernel, hsch,
    Measure.map_apply (hσ.comp measurable_snd) hs,
    Kernel.compProd_apply_eq_compProd_sectR, Measure.compProd_apply ((hσ.comp measurable_snd) hs),
    Kernel.comp_apply' _ _ _ hs, advanceKernel_apply R hc, edgeEndpoint]
  have hf : Measurable (fun w : VectorBrownianSample m => edgeField R a z.2 w b) :=
    (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)
  rw [Measure.map_map measurable_prodMk_left hf,
    lintegral_map ((spinTree R q T).measurable_coe hs) (measurable_prodMk_left.comp hf),
    edgeNoiseKernel_apply R hc]
  apply lintegral_congr
  intro w
  rw [Kernel.sectR_apply, Kernel.comap_apply, spinTree, Kernel.map_apply _ hσ,
    Measure.map_apply hσ hs]
  rfl

private def physicalStart (D : Trial) : Measure (RowEntrance D.N) :=
  (rowRoot (physicalRow D)).map (fun g => (g, 0))

private theorem physicalStart_probability (D : Trial) (hρ : 0 < D.ρ) :
    IsProbabilityMeasure (physicalStart D) := by
  haveI : IsProbabilityMeasure (rowRoot (physicalRow D)) :=
    rowRoot_eq_native D hρ ▸ vectorOffDiagonalOuterLaw_probability D.profile.val D.β (oldTime D)
      D.s (oldTimeBound D)
  exact (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk measurable_const).aemeasurable).2 inferInstance

private theorem rawSpinLaw (D : Trial) (hρ : 0 < D.ρ) (q : ℕ → Level) (hq : Antitone q)
    {j : ℕ} (T : FiniteTerminalGenealogy j) :
    (rawLaw (physicalRow D) q T).map
      (spins (E := VectorBrownianSample D.N) (S := Configuration D.N) T ∘ Prod.snd) =
    spinTree (physicalRow D) q T ∘ₘ physicalStart D := by
  let R := physicalRow D
  haveI : IsProbabilityMeasure (rowRoot R) := by
    rw [rowRoot_eq_native D hρ]
    exact vectorOffDiagonalOuterLaw_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)
  have he (d : ℕ) : IsMarkovKernel (rowScheduleKernel R q d) := by
    constructor
    intro z
    rw [rowScheduleKernel_apply R q (physicalClock_measurable D)
      (Marked.measurable_rowPotential R (physicalClock_measurable D))]
    exact physicalFresh_probability D hρ z.1 _ _ (hq (Nat.le_succ d)) z.2
  rw [rawLaw_eq_compProd R q (rowScheduleKernel R q) he
      (rowScheduleKernel_apply R q (physicalClock_measurable D)
        (Marked.measurable_rowPotential R (physicalClock_measurable D)))]
  letI := rowRecordKernel_markov R q (rowScheduleKernel R q) he T
  letI : IsSFiniteKernel (rowRootRecordKernel R q (rowScheduleKernel R q) T) := by
    unfold rowRootRecordKernel
    infer_instance
  rw [← Measure.map_map (measurable_spins _) measurable_snd, ← Measure.snd,
    Measure.snd_compProd]
  rw [Measure.map_comp _ _ (measurable_spins T)]
  ext s hs
  have hStart : Measurable (fun g : Couplings D.N => (g, (0 : Fin D.N → ℝ))) :=
    measurable_id.prodMk measurable_const
  rw [Measure.bind_apply hs (((rowRootRecordKernel R q (rowScheduleKernel R q) T).map
      (spins T)).aemeasurable), Measure.bind_apply hs (spinTree R q T).aemeasurable, physicalStart,
    lintegral_map ((spinTree R q T).measurable_coe hs) hStart]
  apply lintegral_congr
  intro g
  rw [Kernel.map_apply _ (measurable_spins T), rowRootRecordKernel, Kernel.comap_apply,
    spinTree, Kernel.map_apply _ (measurable_spins T)]

private abbrev SpinPair (D : Trial) := Configuration D.N × Configuration D.N

private def twoArms (D : Trial) (p : Level) : Kernel (RowEntrance D.N) (SpinPair D) :=
  terminalArm D p ×ₖ terminalArm D p

private theorem twoArms_markov (D : Trial) (hρ : 0 < D.ρ) (p : Level) :
    IsMarkovKernel (twoArms D p) := by
  letI := terminalArm_markov D hρ p
  unfold twoArms
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem protectedSpinLaw (semigroup : RowSemigroupStatement) (D : Trial) (hρ : 0 < D.ρ)
    (p q : Level) (hqp : q ≤ p) :
    (rawLaw (physicalRow D) (protectedSchedule p q) protectedTree).map
        (spins (E := VectorBrownianSample D.N) (S := Configuration D.N) protectedTree ∘ Prod.snd) =
      (((twoArms D p ∘ₖ advanceKernel (physicalRow D) q p) ×ₖ twoArms D q) ∘ₖ
        advanceKernel (physicalRow D) 0 q) ∘ₘ physicalStart D := by
  have hq : Antitone (protectedSchedule p q) := (activeProtectedOriginal p q hqp).schedule.1
  rw [rawSpinLaw D hρ _ hq protectedTree]
  simp only [protectedTree, spinTree_advance (physicalRow D) (physicalClock_measurable D),
    spinTree_fork, spinTree_leaf, protectedSchedule]
  have hArm : (rowGibbsKernel (physicalRow D) ∘ₖ advanceKernel (physicalRow D) p 1) ∘ₖ
      advanceKernel (physicalRow D) q p = terminalArm D q := by
    rw [Kernel.comp_assoc, advanceKernel_comp semigroup D q p 1 hqp p.property.2]
    rfl
  rw [hArm]
  rfl

private abbrev PathSample (D : Trial) := VectorDisorderBrownianSample D.N

private def pathLaw (D : Trial) : Measure (PathSample D) :=
  vectorMeasureDisorderTilt D.profile.val D.β (oldTime D) D.s

private instance (D : Trial) : IsProbabilityMeasure (pathLaw D) :=
  vectorMeasureDisorderTilt_probability D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

private theorem physicalLaw_fst (D : Trial) :
    MeasurePreserving (Prod.fst : Sample D → PathSample D) (physicalLaw D) (pathLaw D) :=
  measurePreserving_vectorMeasureSpinPathLaw_fst D.profile.val D.β (oldTime D)
    D.s (oldTimeBound D)

private def enter (D : Trial) (q : Level) (w : PathSample D) : RowEntrance D.N :=
  (w.1.1, WithLp.ofLp (vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (q : ℝ).toNNReal w))

private theorem measurable_enter_past (D : Trial) (q : Level) :
    Measurable[vectorBrownianFiltration D.N (q : ℝ).toNNReal] (enter D q) :=
  (measurable_fst.comp (stronglyMeasurable_initialVectorDisorder D.N _).measurable).prodMk
    ((WithLp.measurable_ofLp 2 _).comp (stronglyAdapted_vectorMeasureState D.profile.val
      D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal).measurable)

private theorem measurable_enter (D : Trial) (q : Level) : Measurable (enter D q) :=
  (measurable_enter_past D q).mono ((vectorBrownianFiltration D.N).le _) le_rfl

private theorem pathLaw_start (D : Trial) (hρ : 0 < D.ρ) :
    (pathLaw D).map (enter D 0) = physicalStart D := by
  have h₀ : enter D 0 = fun w => (w.1.1, 0) := by
    funext w
    simp only [enter, show ((0 : Level) : ℝ) = 0 from rfl, Real.toNNReal_zero,
      vectorMeasureState_zero, WithLp.ofLp_zero]
  let h := fun g : Couplings D.N => (g, (0 : Fin D.N → ℝ))
  have hh : Measurable h := measurable_id.prodMk measurable_const
  rw [h₀, pathLaw, vectorMeasureDisorderTilt_eq_prod _ _ _ _ (oldTimeBound D)]
  change ((vectorMeasureOuterLaw D.profile.val D.β (oldTime D) D.s).prod
    (vectorBrownianMeasure D.N)).map ((h ∘ Prod.fst) ∘ Prod.fst) = _
  rw [← Measure.map_map (hh.comp measurable_fst) measurable_fst, Measure.map_fst_prod]
  simp only [measure_univ, one_smul]
  rw [← Measure.map_map hh measurable_fst,
    vectorMeasureOuterLaw_offDiagonal_marginal _ _ _ _ (oldTimeBound D),
    physicalStart, rowRoot_eq_native D hρ]

private theorem integral_measure_comp_bounded {A B : Type*} [MeasurableSpace A]
    [MeasurableSpace B] (μ : Measure A) [IsProbabilityMeasure μ] (κ : Kernel A B) [IsMarkovKernel κ]
    (F : B → ℝ) (hF : Measurable F) {C : ℝ} (hC : ∀ z, ‖F z‖ ≤ C) :
    (∫ z, F z ∂(κ ∘ₘ μ)) = ∫ z, (∫ y, F y ∂κ z) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply]
  exact (Kernel.integral_comp (bounded_real_integrable _ hF C hC)).trans (by simp)

private theorem norm_kernelIntegral_le {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (κ : Kernel A B) [IsMarkovKernel κ] (F : B → ℝ) {C : ℝ}
    (hC : ∀ y, ‖F y‖ ≤ C) (z : A) : ‖∫ y, F y ∂κ z‖ ≤ C := by
  simpa using norm_integral_le_of_norm_le_const (μ := κ z)
    (Filter.Eventually.of_forall hC)

private theorem delta_toNNReal (a b : Level) (hab : a ≤ b) :
    (a : ℝ).toNNReal + ((b : ℝ) - (a : ℝ)).toNNReal = (b : ℝ).toNNReal := by
  rw [← Real.toNNReal_add a.property.1 (sub_nonneg.mpr hab), add_sub_cancel]

private theorem restart_removeDiagonal (D : Trial) (a b : Level) (hab : a ≤ b)
    (g : Couplings D.N × ℝ) (x : Field D.N) (W : VectorWienerPath D.N) :
    vectorNoiseRestartStatePath (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
        (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) a ((g, x), W) ((b : ℝ) - (a : ℝ)) =
      vectorNoiseRestartStatePath (vectorMeasureDriftData D.profile.val D.β (oldTime D) (oldTimeBound D))
        (Real.sqrt ((1 - oldTime D) * D.β ^ 2)) a (((g.1, 0), x), W) ((b : ℝ) - (a : ℝ)) := by
  apply vectorNoiseStatePath_drift_congr
  · intro u hu y
    change _ • vectorMeasureGradient D.profile.val D.β (oldTime D) _ g y =
      _ • vectorMeasureGradient D.profile.val D.β (oldTime D) _ (g.1, 0) y
    rw [vectorMeasureGradient_diagonal_shift _ _ _ (oldTimeBound D)]
  · rw [vectorRestartHorizon, Real.coe_toNNReal _ (sub_nonneg.mpr a.property.2)]
    exact ⟨sub_nonneg.mpr hab, sub_le_sub_right b.property.2 _⟩

private theorem path_condExp_eq_base (D : Trial) (q : Level) (F : PathSample D → ℝ)
    (hF : Measurable F) (C : ℝ) (hC : ∀ z, ‖F z‖ ≤ C) :
    (pathLaw D)[F | vectorBrownianFiltration D.N (q : ℝ).toNNReal] =ᵐ[pathLaw D]
      (vectorDisorderBrownianMeasure D.N)[F | vectorBrownianFiltration D.N (q : ℝ).toNNReal] := by
  let P := vectorDisorderBrownianMeasure D.N
  let w := fun z : PathSample D => vectorMeasureOuterWeight D.profile.val D.β (oldTime D) D.s z.1
  have hw : StronglyMeasurable[vectorBrownianFiltration D.N (q : ℝ).toNNReal] w :=
    (measurable_vectorMeasureOuterWeight D.profile.val D.β (oldTime D) D.s
      (oldTimeBound D)).stronglyMeasurable.comp_measurable
        (stronglyMeasurable_initialVectorDisorder D.N _).measurable
  have hwm : Measurable w := (hw.mono ((vectorBrownianFiltration D.N).le _)).measurable
  have hn (z : PathSample D) : 0 ≤ w z :=
    div_nonneg (Real.exp_pos _).le
      (vectorMeasureOuterPartition_pos D.profile.val D.β (oldTime D) D.s (oldTimeBound D)).le
  haveI : IsProbabilityMeasure (P.withDensity (fun z => ENNReal.ofReal (w z))) :=
    inferInstanceAs (IsProbabilityMeasure (pathLaw D))
  have hwF : Integrable (w * F) P := by
    have hh : Integrable F (P.withDensity (fun z => ENNReal.ofReal (w z))) :=
      bounded_real_integrable _ hF C hC
    have he := (integrable_withDensity_iff_integrable_smul' hwm.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hh
    change Integrable (fun z => w z * F z) P
    simpa only [ENNReal.toReal_ofReal (hn _), smul_eq_mul] using he
  exact condExp_withDensity_of_pastWeight _ ((vectorBrownianFiltration D.N).le _) w F hw hn
    (bounded_real_integrable _ hF C hC) hwF

private theorem path_condExp_advance (D : Trial) (hρ : 0 < D.ρ)
    (a b : Level) (hab : a ≤ b) (F : RowEntrance D.N → ℝ)
    (hF : Measurable F) (C : ℝ) (hC : ∀ z, ‖F z‖ ≤ C) :
    (pathLaw D)[F ∘ enter D b | vectorBrownianFiltration D.N (a : ℝ).toNNReal] =ᵐ[pathLaw D]
      fun w => ∫ z, F z ∂advanceKernel (physicalRow D) a b (enter D a w) := by
  let d := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let σ := Real.sqrt ((1 - oldTime D) * D.β ^ 2)
  let t := ((b : ℝ) - (a : ℝ)).toNNReal
  let F' := fun z : VectorState D.N => F (z.1.1, WithLp.ofLp z.2)
  have hF' : Measurable F' :=
    hF.comp (measurable_fst.fst.prodMk ((WithLp.measurable_ofLp 2 _).comp measurable_snd))
  have ht : t ≤ vectorRestartHorizon a := by
    apply Real.toNNReal_mono
    exact sub_le_sub_right b.property.2 _
  have h := condExp_vectorAdditiveState_future d σ 0 a t ht F' hF' C (fun z => hC _)
  rw [show (a : ℝ).toNNReal + t = (b : ℝ).toNNReal from delta_toNNReal a b hab] at h
  change (vectorDisorderBrownianMeasure D.N)[F ∘ enter D b |
    vectorBrownianFiltration D.N (a : ℝ).toNNReal] =ᵐ[vectorDisorderBrownianMeasure D.N] _ at h
  have hTilt := (withDensity_absolutelyContinuous
    (μ := vectorDisorderBrownianMeasure D.N)
    (f := fun w => ENNReal.ofReal (vectorMeasureOuterWeight D.profile.val D.β (oldTime D)
      D.s w.1))).ae_eq h
  refine (path_condExp_eq_base D a _ (hF.comp (measurable_enter D b)) C (fun w => hC _)).trans
    (hTilt.trans (.of_forall fun w => ?_))
  dsimp only
  rw [advanceKernel_apply _ (physicalClock_measurable D), physicalEdge_eq_native D hρ _ _ _ hab,
    Measure.map_map measurable_prodMk_left (measurable_nativeEdge D _ _ _ _),
    integral_map (measurable_prodMk_left.comp (measurable_nativeEdge D _ _ _ _)).aemeasurable
      hF.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with W
  change F (w.1.1, WithLp.ofLp (vectorNoiseRestartStatePath d σ a
      ((w.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (a : ℝ).toNNReal w), W)
      (t : ℝ))) = _
  rw [show (t : ℝ) = (b : ℝ) - (a : ℝ) from Real.coe_toNNReal _ (sub_nonneg.mpr hab),
    restart_removeDiagonal D a b hab]
  rfl

private theorem path_integral_advance (D : Trial) (hρ : 0 < D.ρ) (a b : Level)
    (hab : a ≤ b) (F H : RowEntrance D.N → ℝ) (hF : Measurable F) (hH : Measurable H)
    {C M : ℝ} (hC : ∀ z, ‖F z‖ ≤ C) (hM : ∀ z, ‖H z‖ ≤ M) :
    (∫ w, (∫ y, F y ∂advanceKernel (physicalRow D) a b (enter D a w)) *
      H (enter D a w) ∂pathLaw D) =
      ∫ w, F (enter D b w) * H (enter D a w) ∂pathLaw D := by
  let f := F ∘ enter D b
  let g := H ∘ enter D a
  have hf := hF.comp (measurable_enter D b)
  have hg := hH.comp (measurable_enter D a)
  have hfI : Integrable f (pathLaw D) := bounded_real_integrable _ hf C (fun z => hC _)
  have hfg : Integrable (f * g) (pathLaw D) := by
    apply bounded_real_integrable _ (hf.mul hg) (C * M)
    intro w
    change ‖f w * g w‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (hC _) (hM _) (norm_nonneg _) ((norm_nonneg (f w)).trans (hC _))
  have hPull := condExp_mul_of_stronglyMeasurable_right
    (hH.comp (measurable_enter_past D a)).stronglyMeasurable hfg hfI
  calc
    _ = ∫ w, (pathLaw D)[f * g | vectorBrownianFiltration D.N (a : ℝ).toNNReal] w ∂pathLaw D := by
      apply integral_congr_ae
      exact ((path_condExp_advance D hρ a b hab F hF C hC).mul (.refl _ _)).symm.trans hPull.symm
    _ = _ := integral_condExp ((vectorBrownianFiltration D.N).le _)

private theorem stem_integral (D : Trial) (hρ : 0 < D.ρ) (q : Level)
    (F : RowEntrance D.N → ℝ) (hF : Measurable F) {C : ℝ} (hC : ∀ z, ‖F z‖ ≤ C) :
    (∫ z, F z ∂(advanceKernel (physicalRow D) 0 q ∘ₘ physicalStart D)) =
      ∫ w, F (enter D q w) ∂pathLaw D := by
  haveI := physicalStart_probability D hρ
  haveI := advanceKernel_markov D hρ 0 q q.property.1
  rw [integral_measure_comp_bounded _ _ _ hF hC, ← pathLaw_start D hρ,
    integral_map (measurable_enter D 0).aemeasurable
      (hF.stronglyMeasurable.integral_kernel (κ := advanceKernel (physicalRow D) 0 q)).aestronglyMeasurable]
  simpa only [mul_one] using
    path_integral_advance D hρ 0 q q.property.1 F (fun _ => 1) hF measurable_const hC
      (M := 1) (fun _ => by simp)

private def armAverage (D : Trial) (p : Level) (F : SpinPair D → ℝ) (z : RowEntrance D.N) : ℝ :=
  ∫ σ, F σ ∂twoArms D p z

private theorem measurable_armAverage (D : Trial) (p : Level) (F : SpinPair D → ℝ) :
    Measurable (armAverage D p F) := by
  haveI : IsSFiniteKernel (twoArms D p) := by
    unfold twoArms terminalArm
    infer_instance
  exact (measurable_of_finite F).stronglyMeasurable.integral_kernel.measurable

private theorem finite_norm_le_sum {A : Type*} [Fintype A] (F : A → ℝ) (z : A) :
    ‖F z‖ ≤ ∑ y, ‖F y‖ :=
  Finset.single_le_sum (fun y _ => norm_nonneg (F y)) (Finset.mem_univ z)

set_option backward.isDefEq.respectTransparency false in
private theorem protected_integral (semigroup : RowSemigroupStatement) (D : Trial)
    (hρ : 0 < D.ρ) (p q : Level) (hqp : q ≤ p) (F H : SpinPair D → ℝ) :
    (∫ y : Couplings D.N × Records (VectorBrownianSample D.N) (Configuration D.N) protectedTree,
        F (spins protectedTree y.2).1 * H (spins protectedTree y.2).2
        ∂rawLaw (physicalRow D) (protectedSchedule p q) protectedTree) =
      ∫ w, armAverage D p F (enter D p w) * armAverage D q H (enter D q w) ∂pathLaw D := by
  let R := physicalRow D
  let A := twoArms D p
  let B := twoArms D q
  let E := advanceKernel R q p
  let S := advanceKernel R 0 q
  let G := fun y : SpinPair D × SpinPair D => F y.1 * H y.2
  haveI : IsMarkovKernel A := twoArms_markov D hρ p
  haveI : IsMarkovKernel B := twoArms_markov D hρ q
  haveI : IsMarkovKernel E := advanceKernel_markov D hρ q p hqp
  haveI : IsMarkovKernel S := advanceKernel_markov D hρ 0 q q.property.1
  haveI := physicalStart_probability D hρ
  have hG : Measurable G := measurable_of_finite _
  let CF := ∑ y, ‖F y‖
  let CH := ∑ y, ‖H y‖
  have hInt := integral_map (μ := rawLaw R (protectedSchedule p q) protectedTree)
    ((measurable_spins (E := VectorBrownianSample D.N)
      (S := Configuration D.N) protectedTree).comp measurable_snd).aemeasurable hG.aestronglyMeasurable
  refine hInt.symm.trans ?_
  rw [protectedSpinLaw semigroup D hρ p q hqp]
  change (∫ y, G y ∂((((A ∘ₖ E) ×ₖ B) ∘ₖ S) ∘ₘ physicalStart D)) = _
  rw [← Measure.comp_assoc, integral_measure_comp_bounded _ _ G hG (finite_norm_le_sum G)]
  have hSplit (z : RowEntrance D.N) :
      (∫ y, G y ∂((A ∘ₖ E) ×ₖ B) z) =
        (∫ x, armAverage D p F x ∂E z) * armAverage D q H z := by
    rw [Kernel.prod_apply, integral_prod_mul F H,
      Kernel.integral_comp (bounded_real_integrable _ (measurable_of_finite F) CF
        (finite_norm_le_sum F))]
    rfl
  simp_rw [hSplit]
  have hF := measurable_armAverage D p F
  have hH := measurable_armAverage D q H
  have hInner : Measurable (fun z => ∫ x, armAverage D p F x ∂E z) :=
    hF.stronglyMeasurable.integral_kernel.measurable
  have hCF := norm_kernelIntegral_le A F (finite_norm_le_sum F)
  have hCH := norm_kernelIntegral_le B H (finite_norm_le_sum H)
  have hBound (z : RowEntrance D.N) :
      ‖(∫ x, armAverage D p F x ∂E z) * armAverage D q H z‖ ≤ CF * CH := by
    rw [norm_mul]
    exact mul_le_mul (norm_kernelIntegral_le E (armAverage D p F) hCF z)
      (hCH z) (norm_nonneg _) (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  exact (stem_integral D hρ q _ (hInner.mul hH) hBound).trans
    (path_integral_advance D hρ q p hqp _ _ hF hH hCF hCH)

private def permuteDisorder {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Couplings n) : Couplings n :=
  (siteDisorderPermutation π (g, 0)).1

private def permuteField {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ) : Fin n → ℝ :=
  fun i => x (π i)

private theorem measurable_permuteField {n : ℕ} (π : Equiv.Perm (Fin n)) :
    Measurable (permuteField π) :=
  Measurable.of_eval fun i => measurable_pi_apply (π i)

private theorem permuteDisorder_zero {n : ℕ} (π : Equiv.Perm (Fin n)) (g : Couplings n) :
    siteDisorderPermutation π (g, 0) = (permuteDisorder π g, 0) := by
  simp only [permuteDisorder, siteDisorderPermutation_apply]

private theorem permuteField_toLp {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n → ℝ) :
    WithLp.toLp 2 (permuteField π x) = siteFieldPermutation π (WithLp.toLp 2 x) := by
  ext i
  rw [siteFieldPermutation_apply]
  rfl

private theorem edgeField_permute (D : Trial) (π : Equiv.Perm (Fin D.N)) (a b : Level)
    (x : Fin D.N → ℝ) (w : VectorBrownianSample D.N) :
    edgeField (physicalRow D) a (permuteField π x) (siteBrownianPermutation π w) b =
      permuteField π (edgeField (physicalRow D) a x w b) := by
  ext i
  have he : siteBrownianPermutation π w i = w (π i) := by
    simpa only [siteBrownianPermutation, Equiv.symm_apply_apply] using
      (MeasurableEquiv.piCongrLeft_apply_apply π.symm
        (β := fun _ => Paper.BrownianSample) w (π i))
  simp only [edgeField, physicalRow, permuteField, he]

private theorem rowPotential_permute (D : Trial) (hρ : 0 < D.ρ) (π : Equiv.Perm (Fin D.N))
    (g : Couplings D.N) (q : Level) (x : Fin D.N → ℝ) :
    rowPotential (physicalRow D) (permuteDisorder π g) q (permuteField π x) =
      rowPotential (physicalRow D) g q x := by
  simp only [rowPotential_eq_native D hρ, permuteField_toLp, ← permuteDisorder_zero]
  exact vectorMeasureTailPotential_site_permutation D.profile.val π D.β (oldTime D)
    (oldTimeBound D) q (g, 0) (WithLp.toLp 2 x)

private theorem freshEdge_permute (D : Trial) (hρ : 0 < D.ρ) (π : Equiv.Perm (Fin D.N))
    (g : Couplings D.N) (a b : Level) (x : Fin D.N → ℝ) :
    (freshEdge (physicalRow D) g a b x).map (siteBrownianPermutation π) =
      freshEdge (physicalRow D) (permuteDisorder π g) a b (permuteField π x) := by
  let R := physicalRow D
  let z : RowEdgeParameters D.N := (permuteDisorder π g, a, b, permuteField π x)
  have hden : Measurable (rowEdgeDensity R z) :=
    (measurable_rowEdgeDensity R (physicalClock_measurable D)
      (Marked.measurable_rowPotential R (physicalClock_measurable D))).comp measurable_prodMk_left
  have he (w : VectorBrownianSample D.N) :
      rowEdgeDensity R (g, a, b, x) w = rowEdgeDensity R z (siteBrownianPermutation π w) := by
    simp only [rowEdgeDensity, z, R, edgeField_permute D π, rowPotential_permute D hρ π]
  change ((vectorBrownianMeasure D.N).withDensity (rowEdgeDensity R (g,a,b,x))).map
    (siteBrownianPermutation π) = (vectorBrownianMeasure D.N).withDensity (rowEdgeDensity R z)
  rw [show rowEdgeDensity R (g,a,b,x) = fun w => rowEdgeDensity R z (siteBrownianPermutation π w) from
    funext he]
  rw [map_withDensity_pullback _ _ (siteBrownianPermutation π).measurable _ hden,
    (measurePreserving_siteBrownianPermutation π).map_eq]

private theorem edgeEndpoint_permute (D : Trial) (hρ : 0 < D.ρ) (π : Equiv.Perm (Fin D.N))
    (g : Couplings D.N) (a b : Level) (x : Fin D.N → ℝ) :
    (edgeEndpoint (physicalRow D) g a b x).map (permuteField π) =
      edgeEndpoint (physicalRow D) (permuteDisorder π g) a b (permuteField π x) := by
  let R := physicalRow D
  have hf (u : Fin D.N → ℝ) :
      Measurable (fun w : VectorBrownianSample D.N => edgeField R a u w b) :=
    (measurable_edgeField_fixed R a b).comp (measurable_const.prodMk measurable_id)
  rw [edgeEndpoint, edgeEndpoint, Measure.map_map (measurable_permuteField π) (hf x),
    ← freshEdge_permute D hρ π g a b x, Measure.map_map (hf _) (siteBrownianPermutation π).measurable]
  congr 1
  funext w
  exact (edgeField_permute D π a b x w).symm

private theorem rowGibbs_permute (D : Trial) (π : Equiv.Perm (Fin D.N))
    (g : Couplings D.N) (x : Fin D.N → ℝ) :
    (rowGibbs (physicalRow D) g x).map (siteSpinPermutation π) =
      rowGibbs (physicalRow D) (permuteDisorder π g) (permuteField π x) := by
  let E := siteSpinPermutation π
  have hEnergy (σ : Configuration D.N) :
      rowEnergy (physicalRow D) (permuteDisorder π g) (permuteField π x) (E σ) =
        rowEnergy (physicalRow D) g x σ := by
    simp only [physicalRowEnergy_eq, permuteField_toLp, ← permuteDisorder_zero, E]
    exact vectorTerminalExponent_site_permutation π D.β (oldTime D) (g, 0) (WithLp.toLp 2 x) σ
  have hSum : (∑ σ, Real.exp (rowEnergy (physicalRow D) (permuteDisorder π g)
      (permuteField π x) σ)) = ∑ σ, Real.exp (rowEnergy (physicalRow D) g x σ) := by
    rw [← E.sum_comp]
    simp_rw [hEnergy]
  apply Measure.ext_of_singleton
  intro σ
  obtain ⟨τ, rfl⟩ := E.surjective σ
  rw [Measure.map_apply (measurable_of_finite E) (measurableSet_singleton _)]
  rw [show E ⁻¹' {E τ} = {τ} by ext v; simp [E.injective.eq_iff]]
  simp only [rowGibbs, withDensity_apply _ (measurableSet_singleton _), Measure.restrict_singleton,
    Measure.count_singleton, one_smul, lintegral_dirac, hEnergy, hSum]

private theorem terminalArm_apply (D : Trial) (p : Level) (z : RowEntrance D.N) :
    terminalArm D p z =
      (edgeEndpoint (physicalRow D) z.1 p 1 z.2).bind (rowGibbs (physicalRow D) z.1) := by
  rw [terminalArm, Kernel.comp_apply, advanceKernel_apply _ (physicalClock_measurable D),
    bind_map_of_measurable _ _ measurable_prodMk_left _ (rowGibbsKernel (physicalRow D)).measurable]
  simp only [Function.comp_def, rowGibbsKernel_apply]

private theorem terminalArm_permute (D : Trial) (hρ : 0 < D.ρ)
    (π : Equiv.Perm (Fin D.N)) (p : Level) (z : RowEntrance D.N) :
    (terminalArm D p z).map (siteSpinPermutation π) =
      terminalArm D p (permuteDisorder π z.1, permuteField π z.2) := by
  let R := physicalRow D
  have hm (g : Couplings D.N) : Measurable (rowGibbs R g) := by
    simpa only [Function.comp_def, rowGibbsKernel_apply] using
      ((rowGibbsKernel R).measurable.comp
        (measurable_prodMk_left : Measurable (Prod.mk g : (Fin D.N → ℝ) → RowEntrance D.N)))
  rw [terminalArm_apply, terminalArm_apply, map_bind_of_measurable _ _ (hm z.1) _
    (measurable_of_finite (siteSpinPermutation π)), ← edgeEndpoint_permute D hρ π,
    bind_map_of_measurable _ _ (measurable_permuteField π) _ (hm (permuteDisorder π z.1))]
  congr 1
  funext x
  exact rowGibbs_permute D π z.1 x

private theorem enter_permute (D : Trial) (π : Equiv.Perm (Fin D.N)) (p : Level)
    (w : PathSample D) : enter D p (siteSamplePermutation π w) =
      (permuteDisorder π (enter D p w).1, permuteField π (enter D p w).2) := by
  have hp : (p : ℝ).toNNReal ≤ 1 := by
    simpa only [Real.toNNReal_one] using Real.toNNReal_mono p.property.2
  rw [enter, enter, vectorMeasureState_site_permutation _ π _ _ (oldTimeBound D) _ hp]
  apply Prod.ext
  · change (siteDisorderPermutation π w.1).1 = permuteDisorder π w.1.1
    simp only [permuteDisorder, siteDisorderPermutation_apply]
  · funext i
    exact siteFieldPermutation_apply π _ i

private def spinRead (D : Trial) (i : Fin D.N) (s : SpinPair D) : ℝ :=
  Paper.spinSign (s.1 i) * Paper.spinSign (s.2 i)

private def rawClipRead (D : Trial) (q : Level) (s : SpinPair D) : ℝ :=
  clip (endpointWidth D.N) (overlap D.N s.1 s.2 - expectedSelfOverlap D q)

private def centeredClipRead (D : Trial) (q : Level) (s : SpinPair D) : ℝ :=
  centeredPairClip D q s.1 s.2

private theorem overlap_permute {n : ℕ} (π : Equiv.Perm (Fin n)) (σ τ : Configuration n) :
    overlap n (siteSpinPermutation π σ) (siteSpinPermutation π τ) = overlap n σ τ := by
  simp only [overlap, siteSpinPermutation_apply]
  rw [Equiv.sum_comp π (fun i => Paper.spinSign (σ i) * Paper.spinSign (τ i))]

private theorem centered_average_permute (D : Trial) (hρ : 0 < D.ρ)
    (π : Equiv.Perm (Fin D.N)) (q : Level) (w : PathSample D) :
    armAverage D q (centeredClipRead D q) (enter D q (siteSamplePermutation π w)) =
      armAverage D q (centeredClipRead D q) (enter D q w) := by
  haveI := terminalArm_markov D hρ q
  let f := siteSpinPermutation π
  have hf : Measurable f := measurable_of_finite _
  rw [enter_permute, armAverage, twoArms, Kernel.prod_apply, ← terminalArm_permute D hρ π,
    Measure.map_prod_map _ _ hf hf,
    integral_map (hf.prodMap hf).aemeasurable (measurable_of_finite (centeredClipRead D q)).aestronglyMeasurable]
  simp only [f, centeredClipRead, centeredPairClip, Prod.map_fst, Prod.map_snd, overlap_permute,
    armAverage, twoArms, Kernel.prod_apply]

private theorem arm_restart (D : Trial) (hρ : 0 < D.ρ) (q : Level) (w : PathSample D) :
    terminalArm D q (enter D q w) =
      cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) q
        (w.1, vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal w) := by
  rw [terminalArm_native D hρ, physicalNativeForkArm, Kernel.comap_apply]
  simp only [enter, WithLp.toLp_ofLp]
  exact (cavityVectorEndpointSpinKernel_removeDiagonal _ _ _ (oldTimeBound D) q w.1 _).symm

private theorem rawClip_average (D : Trial) (hρ : 0 < D.ρ) (q : Level) (z : Sample D) :
    armAverage D q (rawClipRead D q) (enter D q z.1) = pairClip D q z := by
  let z₀ := enter D q z.1
  let μ := terminalArm D q z₀
  haveI := terminalArm_markov D hρ q
  haveI : IsProbabilityMeasure μ := inferInstance
  have hI : Integrable (rawClipRead D q) (μ.prod μ) :=
    bounded_real_integrable _ (measurable_of_finite _) _ (finite_norm_le_sum _)
  have hw (σ : Configuration D.N) : μ.real {σ} = jointSpinWeight D q z σ := by
    change (terminalArm D q (enter D q z.1)).real {σ} = _
    rw [arm_restart D hρ]
    rfl
  rw [armAverage, twoArms, Kernel.prod_apply, integral_fintype hI, Fintype.sum_prod_type, pairClip]
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => ?_
  rw [show ({(σ, τ)} : Set (SpinPair D)) = {σ} ×ˢ {τ} by ext y; simp [Prod.ext_iff],
    Measure.real_def, Measure.prod_prod, ENNReal.toReal_mul]
  simp only [← Measure.real_def, hw, smul_eq_mul, rawClipRead]

private theorem centeredClip_average (D : Trial) (hρ : 0 < D.ρ) (q : Level) (z : Sample D) :
    armAverage D q (centeredClipRead D q) (enter D q z.1) = projectedClip D q z := by
  haveI := twoArms_markov D hρ q
  have hI : Integrable (rawClipRead D q) (twoArms D q (enter D q z.1)) :=
    bounded_real_integrable _ (measurable_of_finite _) _ (finite_norm_le_sum _)
  change (∫ y, rawClipRead D q y - clipMean D q ∂twoArms D q (enter D q z.1)) = _
  rw [integral_sub hI (integrable_const _), integral_const]
  simpa only [probReal_univ, one_smul, projectedClip, armAverage] using
    congrArg (fun a : ℝ => a - clipMean D q) (rawClip_average D hρ q z)

private theorem integral_centeredClip_average (D : Trial) (hρ : 0 < D.ρ) (q : Level) :
    (∫ w, armAverage D q (centeredClipRead D q) (enter D q w) ∂pathLaw D) = 0 := by
  let f := armAverage D q (rawClipRead D q) ∘ enter D q
  haveI := twoArms_markov D hρ q
  have hf := (measurable_armAverage D q (rawClipRead D q)).comp (measurable_enter D q)
  have hF : Integrable f (pathLaw D) := bounded_real_integrable _ hf _
    (fun w => norm_kernelIntegral_le (twoArms D q) (rawClipRead D q)
      (finite_norm_le_sum _) (enter D q w))
  have hMean : clipMean D q = ∫ w, f w ∂pathLaw D := by
    rw [clipMean, ← (physicalLaw_fst D).map_eq,
      integral_map (physicalLaw_fst D).measurable.aemeasurable hf.aestronglyMeasurable]
    exact integral_congr_ae (.of_forall fun z => (rawClip_average D hρ q z).symm)
  have h (w : PathSample D) :
      armAverage D q (centeredClipRead D q) (enter D q w) = f w - clipMean D q :=
    (centeredClip_average D hρ q (w, fun _ => false)).trans
      (congrArg (fun a : ℝ => a - clipMean D q) (rawClip_average D hρ q (w, fun _ => false)).symm)
  simp_rw [h]
  rw [integral_sub hF (integrable_const _), integral_const, probReal_univ, one_smul, ← hMean, sub_self]

private def siteSquare (D : Trial) (q : Level) (i : Fin D.N) : PathSample D → ℝ :=
  vectorMeasureSiteSquare D.profile.val D.β (oldTime D) (oldTimeBound D) q i

private theorem armAverage_spinRead (D : Trial) (hρ : 0 < D.ρ) (q : Level) (i : Fin D.N) :
    (fun w => armAverage D q (spinRead D i) (enter D q w)) =ᵐ[pathLaw D] siteSquare D q i := by
  haveI := terminalArm_markov D hρ q
  let f := fun σ : Configuration D.N => Paper.spinSign (σ i)
  have he (z : RowEntrance D.N) :
      armAverage D q (spinRead D i) z = (∫ σ, f σ ∂terminalArm D q z) ^ 2 := by
    rw [armAverage, twoArms, Kernel.prod_apply]
    change (∫ s, f s.1 * f s.2 ∂(terminalArm D q z).prod (terminalArm D q z)) = _
    rw [integral_prod_mul f f, pow_two]
  have hm := (measurable_armAverage D q (spinRead D i)).comp (measurable_enter D q)
  have hm' : Measurable (siteSquare D q i) :=
    measurable_vectorMeasureSiteSquare D.profile.val D.β (oldTime D) (oldTimeBound D) q i
  rw [← (physicalLaw_fst D).map_eq]
  apply (ae_map_iff (physicalLaw_fst D).measurable.aemeasurable (measurableSet_eq_fun hm hm')).2
  have ht : oldTime D < 1 := sub_lt_self 1 hρ
  have hA := vectorConditionalTerminalSpinKernel_eq_endpoint (n := D.N)
    D.profile.val D.β (oldTime D) D.s (oldTimeBound D) q
  have hB := vectorConditionalTerminalSpinKernel_first_moment D.profile.val D.β (oldTime D)
    D.s D.positiveBeta.ne' ht q i
  filter_upwards [hA, hB] with w hA hB
  dsimp only [Function.comp_apply]
  rw [he, arm_restart D hρ, ← hA]
  simpa only [f, siteSquare, vectorMeasureSiteSquare] using congrArg (fun r : ℝ => r ^ 2) hB

private theorem averaged_site_product (D : Trial) (hρ : 0 < D.ρ)
    (p q : Level) (i : Fin D.N) :
    (∫ w, siteSquare D p i w * armAverage D q (centeredClipRead D q) (enter D q w)
      ∂pathLaw D) = clippedCovariance D p q := by
  let H := armAverage D q (centeredClipRead D q) ∘ enter D q
  let M := vectorMeasureSelfSquare (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D) p
  let e := expectedSelfOverlap D p
  let C := ∑ u, ‖centeredClipRead D q u‖
  haveI := twoArms_markov D hρ q
  have hH : Measurable H :=
    (measurable_armAverage D q (centeredClipRead D q)).comp (measurable_enter D q)
  have hC (w : PathSample D) : ‖H w‖ ≤ C :=
    norm_kernelIntegral_le (twoArms D q) (centeredClipRead D q)
      (finite_norm_le_sum _) (enter D q w)
  have hHI : Integrable H (pathLaw D) := bounded_real_integrable H hH C hC
  have hs (j : Fin D.N) : Measurable (siteSquare D p j) :=
    measurable_vectorMeasureSiteSquare D.profile.val D.β (oldTime D) (oldTimeBound D) p j
  have hSI (j : Fin D.N) : Integrable (fun w => siteSquare D p j w * H w) (pathLaw D) := by
    apply bounded_real_integrable _ ((hs j).mul hH) C
    intro w
    have hb := vectorMeasureSiteSquare_bounds D.profile.val D.β (oldTime D) (oldTimeBound D) p j w
    change ‖siteSquare D p j w * H w‖ ≤ C
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ siteSquare D p j w from hb.1)]
    exact (mul_le_of_le_one_left (norm_nonneg _) hb.2).trans (hC w)
  have hAvg : M = fun w => (∑ j, siteSquare D p j w) / D.N :=
    vectorMeasureSelfSquare_eq_average D.profile.val D.β (oldTime D) (oldTimeBound D) p
  have hM : Measurable M := by
    rw [hAvg]
    exact (Finset.measurable_sum _ (fun j _ => hs j)).div_const _
  have hPoint (w : PathSample D) :
      M w * H w = (∑ j, siteSquare D p j w * H w) / D.N := by
    rw [hAvg]
    change ((∑ j, siteSquare D p j w) / (D.N : ℝ)) * H w = _
    rw [div_mul_eq_mul_div, Finset.sum_mul]
  have hMI : Integrable (fun w => M w * H w) (pathLaw D) := by
    simp_rw [hPoint]
    exact (integrable_finsetSum _ fun j _ => hSI j).div_const _
  have hFlip (j : Fin D.N) :
      (∫ w, siteSquare D p j w * H w ∂pathLaw D) = ∫ w, siteSquare D p i w * H w ∂pathLaw D := by
    let π := Equiv.swap j i
    have hp := (measurePreserving_siteSamplePermutation_tilt D.profile.val π D.β (oldTime D) D.s
      (oldTimeBound D)).integral_comp (siteSamplePermutation π).measurableEmbedding
        (fun w => siteSquare D p j w * H w)
    simpa only [pathLaw, Function.comp_def, H, siteSquare, vectorMeasureSiteSquare_site_permutation,
      π, Equiv.swap_apply_left, centered_average_permute D hρ] using hp.symm
  have hAvgInt :
      (∫ w, M w * H w ∂pathLaw D) = ∫ w, siteSquare D p i w * H w ∂pathLaw D := by
    simp_rw [hPoint]
    rw [integral_div, integral_finsetSum _ (fun j _ => hSI j)]
    simp_rw [hFlip]
    have hn : (D.N : ℝ) ≠ 0 := by exact_mod_cast D.positiveSize.ne'
    simp [hn]
  have hc : (∫ w, H w ∂pathLaw D) = 0 := integral_centeredClip_average D hρ q
  calc
    _ = ∫ w, M w * H w ∂pathLaw D := hAvgInt.symm
    _ = ∫ w, (M w - e) * H w ∂pathLaw D := by
      simp_rw [sub_mul]
      rw [integral_sub hMI (hHI.const_mul e), integral_const_mul, hc, mul_zero, sub_zero]
    _ = clippedCovariance D p q := by
      have hm : Measurable (fun w : PathSample D => (M w - e) * H w) :=
        (hM.sub_const e).mul hH
      rw [← (physicalLaw_fst D).map_eq,
        integral_map (physicalLaw_fst D).measurable.aemeasurable hm.aestronglyMeasurable]
      apply integral_congr_ae
      exact .of_forall fun z => congrArg ((M z.1 - e) * ·) (centeredClip_average D hρ q z)

private theorem face_one_zero :
    sourceFace 1 0 = sourceAxis (fun _ => 0) 0 1 := by
  funext i
  fin_cases i <;> simp [sourceFace, sourceAxis, sourceParameter, Function.update, projIcc]

private theorem physical_source_integral (D : Trial) {l : ℕ} (G : OriginalTree l)
    (h : sourcePhysicalSpinsLaw D G 0 = physicalSpinsLaw D G)
    (Q : (Fin l → Configuration D.N) → ℝ) :
    originalTestValue D (sourceFace 1 0) G
      (fun σ => Q (fun i => sourcePhysicalSpin D 0 (σ i))) =
    ∫ y : Couplings D.N × Records (VectorBrownianSample D.N) (Configuration D.N) G.tree,
      Q (fun i => spinAt (T := G.tree) (G.labels i) y.2) ∂rawLaw (physicalRow D) G.level G.tree := by
  have hSrc : Measurable (fun y : Couplings ((D.N - 1) + 2) ×
      Records (VectorBrownianSample ((D.N - 1) + 2)) (SourceSpin D) G.tree =>
      fun i : Fin l => spinAt (T := G.tree) (G.labels i) y.2) :=
    Measurable.of_eval fun i => (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  have hPush : Measurable (fun y : Couplings ((D.N - 1) + 2) ×
      Records (VectorBrownianSample ((D.N - 1) + 2)) (SourceSpin D) G.tree =>
      fun i : Fin l => sourcePhysicalSpin D 0 (spinAt (T := G.tree) (G.labels i) y.2)) :=
    (measurable_of_finite (fun s : Fin l → SourceSpin D =>
      fun i => sourcePhysicalSpin D 0 (s i))).comp hSrc
  have hPhys : Measurable (fun y : Couplings D.N ×
      Records (VectorBrownianSample D.N) (Configuration D.N) G.tree =>
      fun i : Fin l => spinAt (T := G.tree) (G.labels i) y.2) :=
    Measurable.of_eval fun i => (measurable_observationLeafSpin G.tree (G.labels i)).comp measurable_snd
  have hQ : Measurable Q := measurable_of_finite _
  calc
    _ = ∫ s, Q s ∂sourcePhysicalSpinsLaw D G 0 := by
      rw [sourcePhysicalSpinsLaw, integral_map hPush.aemeasurable hQ.aestronglyMeasurable,
        face_one_zero]
      rfl
    _ = _ := by
      rw [h, physicalSpinsLaw, integral_map hPhys.aemeasurable hQ.aestronglyMeasurable]

private theorem source_four_integral (semigroup : RowSemigroupStatement) (D : Trial) (hρ : 0 < D.ρ)
    (p q : Level) (hqp : q ≤ p)
    (h : sourcePhysicalSpinsLaw D (activeProtectedOriginal p q hqp) 0 =
      physicalSpinsLaw D (activeProtectedOriginal p q hqp))
    (F H : SpinPair D → ℝ) :
    originalTestValue D (sourceFace 1 0) (activeProtectedOriginal p q hqp)
      (fun σ => F (sourcePhysicalSpin D 0 (σ 0), sourcePhysicalSpin D 0 (σ 1)) *
        H (sourcePhysicalSpin D 0 (σ 2), sourcePhysicalSpin D 0 (σ 3))) =
      ∫ w, armAverage D p F (enter D p w) * armAverage D q H (enter D q w) ∂pathLaw D := by
  let Q := fun s : Fin 4 → Configuration D.N => F (s 0, s 1) * H (s 2, s 3)
  change originalTestValue D (sourceFace 1 0) (activeProtectedOriginal p q hqp)
    (fun σ => Q (fun i => sourcePhysicalSpin D 0 (σ i))) = _
  rw [physical_source_integral D _ h Q]
  exact protected_integral semigroup D hρ p q hqp F H

private theorem armAverage_one (D : Trial) (hρ : 0 < D.ρ) (p : Level) (z : RowEntrance D.N) :
    armAverage D p (fun _ => 1) z = 1 := by
  haveI := twoArms_markov D hρ p
  simp [armAverage]

public theorem main : SKUpper.PhysicalSourceEndpointStatement → SKUpper.RowSemigroupStatement →
    SKUpper.RowPotentialJointContinuityStatement → SKUpper.ActiveProtectedPhysicalCovarianceStatement := by
  intro endpoint semigroup _ D K trial domain p q hpq
  let G := activeProtectedOriginal p q hpq.2.2
  have hρ := sourceTimePositive domain
  obtain ⟨hoverlap, hlaw, _⟩ := endpoint D K trial domain 4 G (by decide) 0
  let i : Fin D.N := ⟨D.N - 1, by have := D.positiveSize; omega⟩
  have hprobe (σ : SourceSpin D) :
      sourceProbeFeature D 0 σ = Paper.spinSign (sourcePhysicalSpin D 0 σ i) := by
    simp [sourceProbeFeature, sourcePhysicalSpin, probeSite, i]
  have hspin (σ : Fin 4 → SourceSpin D) :
      activeProbeProduct D 0 1 σ = spinRead D i
        (sourcePhysicalSpin D 0 (σ 0), sourcePhysicalSpin D 0 (σ 1)) := by
    simp only [activeProbeProduct, spinRead, hprobe]
  have hclip (σ : Fin 4 → SourceSpin D) :
      activeProtectedClipReadout D q 0 σ = centeredClipRead D q
        (sourcePhysicalSpin D 0 (σ 2), sourcePhysicalSpin D 0 (σ 3)) := by
    simp only [activeProtectedClipReadout, centeredClipRead, centeredPairClip, hoverlap]
  have hC := source_four_integral semigroup D hρ p q hpq.2.2 hlaw (fun _ => 1) (centeredClipRead D q)
  simp only [one_mul, armAverage_one D hρ] at hC
  have hZero : originalTestValue D (sourceFace 1 0) G (activeProtectedClipReadout D q 0) = 0 := by
    rw [funext hclip]
    exact hC.trans (integral_centeredClip_average D hρ q)
  rw [activeProtectedFullReadout, activeRawCovariance, hZero, mul_zero, sub_zero]
  simp_rw [hspin, hclip]
  rw [source_four_integral semigroup D hρ p q hpq.2.2 hlaw]
  refine (integral_congr_ae ?_).trans (averaged_site_product D hρ p q i)
  filter_upwards [armAverage_spinRead D hρ p i] with w hw
  exact congrArg (fun t : ℝ => t * armAverage D q (centeredClipRead D q) (enter D q w)) hw

end SKUpper.W.K_III_2_3_protected_physical_c2bead1e53de
