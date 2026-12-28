module
public import SKUpper.MarkedAdapters.PartialVarianceTreeV4
import SKUpper.MarkedAdapters.IncidentBondPotentialV4
import all SKUpper.MarkedAdapters.IncidentShiftAnalysis
import all SKUpper.MarkedAdapters.RetainedIndependentPairV4
import SKUpper.Joint.ContractedMeets
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main
import Batteries.Tactic.OpenPrivate
import QuantitativePaper.NormalizedExponentialObservableJets
import QuantitativePaper.VectorInterpolationNoise
import FourPapersCommon.GaussianSelectedMovingZeroHeat
import FourPapersCommon.ClosedSecondOrderUniformLimit

noncomputable section
open Filter MeasureTheory ProbabilityTheory Set FourPapersCommon QuantitativePaper
open scoped Topology ContDiff NNReal ENNReal BigOperators

namespace SKUpper.Marked.IncidentFinite

open SpinGlass.AT FiniteTerminalGenealogy

open private meets_two from SKUpper.MarkedAdapters.RetainedIndependentPairV4

open private energyPotential dyadicEnergyPotential dyadicEnergyPotential_tendsto
  gridMass_antitone rowPotential_eq_energyPotential rowPotential_terminal
  from SKUpper.MarkedAdapters.IncidentShiftAnalysis
open private admissible_rounded rowBondLinear rowBondLinear_add rowPotential_abs_bound
  rowPotentialConst rowFieldEnergy rowNoiseSize rowNoiseSize_nonneg norm_edgeField_le
  row_clock_measurable measurable_rowPotential rowPartition_pos edgeLogWeight
  rowGibbsWeight rowTreeWeight measurable_rowTreeWeight treeContinuation_eq_density
  finite_referenceContinuation oldWeight measurable_oldWeight oldWeight_nonneg
  tendsto_rowPotential_rounded tendsto_rowTreeWeight_rounded rowGrowth rowTreeWeight_le
  treeAdvanceCount treeNoiseSize treeNoiseSize_rounded integrable_exp_treeNoiseSize
  from SKUpper.W.K_III_1_9_12556cecc4cc.Main

private theorem spatialJetLimits {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] (f : ℕ → E → ℝ) (U : E → ℝ) (C : ℕ → ℝ)
    (hC : ∀ r, 0 ≤ C r) (hs : ∀ j, ContDiff ℝ ∞ (f j))
    (hb : ∀ r : ℕ, 1 ≤ r → ∀ j x, ‖iteratedFDeriv ℝ r (f j) x‖ ≤ C r)
    (hU : ∀ x, Tendsto (fun j => f j x) atTop (𝓝 (U x))) :
    ContDiff ℝ ∞ U ∧ ∀ r x, Tendsto
      (fun j => iteratedFDeriv ℝ r (f j) x) atTop (𝓝 (iteratedFDeriv ℝ r U x)) := by
  have advance (r : ℕ) (hr : ∀ x, Tendsto (fun k => iteratedFDeriv ℝ r (f k) x) atTop
      (𝓝 (iteratedFDeriv ℝ r U x))) :
      Differentiable ℝ (iteratedFDeriv ℝ r U) ∧ ∀ x,
        Tendsto (fun k => iteratedFDeriv ℝ (r+1) (f k) x) atTop
          (𝓝 (iteratedFDeriv ℝ (r+1) U x)) := by
    have hS k : ContDiff ℝ ∞ (iteratedFDeriv ℝ r (f k)) :=
      (hs k).iteratedFDeriv_right (by simp)
    have hlip k : LipschitzWith (C (r+1)).toNNReal (iteratedFDeriv ℝ r (f k)) := by
      apply lipschitzWith_of_nnnorm_fderiv_le ((hS k).differentiable (by simp))
      intro x
      rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (hC _), norm_fderiv_iteratedFDeriv]
      exact hb _ (by omega) k x
    have hlip' k : LipschitzWith (C (r+2)).toNNReal (fderiv ℝ (iteratedFDeriv ℝ r (f k))) :=
      lipschitz_fderiv_of_secondJet_bound _ (hS k) _ (hC _) (fun x => by
        rw [norm_secondJet_iteratedFDeriv (f k) (hs k)]
        exact hb _ (by omega) k x)
    obtain ⟨V, hV, hd, _, _⟩ := QuantitativeFollowup.exists_local_derivative_limit_of_pointwise
      (fun k => iteratedFDeriv ℝ r (f k)) (iteratedFDeriv ℝ r U)
      (fun k => (hS k).differentiable (by simp)) _ _ hlip hlip' hr
    refine ⟨fun x => (hd x).differentiableAt, fun x => ?_⟩
    rw [show V = fderiv ℝ (iteratedFDeriv ℝ r U) from funext fun y => (hd y).fderiv.symm] at hV
    let L := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) =>
      E) ℝ).symm
    have ht := (tendstoLocallyUniformlyOn_univ.mpr hV).tendsto_at (mem_univ x)
    simpa only [iteratedFDeriv_succ_eq_comp_left, Function.comp_def] using
      (L.continuous.tendsto _).comp ht
  have hv (r : ℕ) : ∀ x, Tendsto (fun k => iteratedFDeriv ℝ r (f k) x) atTop
      (𝓝 (iteratedFDeriv ℝ r U x)) := by
    induction r with
    | zero =>
      intro x
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
        ((continuousMultilinearCurryFin0 ℝ E ℝ).symm.continuous.tendsto
          (U x)).comp (hU x)
    | succ r ih => exact (advance r ih).2
  exact ⟨contDiff_of_differentiable_iteratedFDeriv (fun r _ => (advance r (hv r)).1), hv⟩

private theorem energyPotential_smooth_bound {m : ℕ} (R : CascadeRow m)
    (hR : ∀ i, Monotone (R.clock i)) (a : Level) :
    ContDiff ℝ ∞ (energyPotential R a) ∧ ∀ r : ℕ, 1 ≤ r → ∀ x,
      ‖iteratedFDeriv ℝ r (energyPotential R a) x‖ ≤
        finiteStateSpatialJetBound (Configuration m) m r := by
  let f := dyadicEnergyPotential R a
  let U := energyPotential R a
  let C := finiteStateSpatialJetBound (Configuration m) m
  have hC (r : ℕ) : 0 ≤ C r := finiteStateSpatialJetBound_nonneg _ _ _
  have hs (k : ℕ) : ContDiff ℝ ∞ (f k) :=
    contDiff_finiteStateGaussianTerminalCascade _ _ (fun _ => Paper.parisiCDF_nonneg R.μ _) _ _
  have hb (r : ℕ) (hr : 1 ≤ r) (k : ℕ) (x : FiniteStateField (Configuration m)) :
      ‖iteratedFDeriv ℝ r (f k) x‖ ≤ C r :=
    norm_finiteStateCascade_jet_le_uniform _ _
      (fun _ => Paper.parisiCDF_nonneg R.μ _) (Paper.parisiCDF_le_one R.μ _)
      (gridMass_antitone R a _) _ _ r hr x
  obtain ⟨hS,hV⟩ := spatialJetLimits f U C hC hs hb (dyadicEnergyPotential_tendsto R hR a)
  exact ⟨hS, fun r hr x => le_of_tendsto (hV r x).norm (.of_forall (fun k => hb r hr k x))⟩

local instance {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℕ) :
    MeasurableSpace (E [×r]→L[ℝ] F) := borel _

local instance {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (r : ℕ) :
    BorelSpace (E [×r]→L[ℝ] F) := ⟨rfl⟩

local instance {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] (r : ℕ) :
    FiniteDimensional ℝ (E [×r]→L[ℝ] F) := by
  induction r with
  | zero =>
    let L := continuousMultilinearCurryFin0 ℝ E F
    exact FiniteDimensional.of_injective L.toLinearEquiv.toLinearMap L.injective
  | succ r ih =>
    let := ih
    let L := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) => E) F
    exact FiniteDimensional.of_injective L.toLinearEquiv.toLinearMap L.injective

private theorem measurable_spatialFDeriv {E F Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Ω] (f : E → Ω → F) (h : ∀ y, Measurable (f y))
    (hd : ∀ z, Differentiable ℝ (fun y => f y z)) (x : E) :
    Measurable (fun z => fderiv ℝ (fun y => f y z) x) := by
  classical
  let b := Module.finBasis ℝ E
  let t (n : ℕ) : ℝ := 1 / (n + 1)
  have ht : Tendsto t atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
      .of_forall fun n => by simpa only [mem_compl_iff, mem_singleton_iff] using
        (show t n ≠ 0 by dsimp [t]; positivity)⟩
  have hm (i : Fin (Module.finrank ℝ E)) :
      Measurable (fun z => fderiv ℝ (fun y => f y z) x (b i)) := by
    apply measurable_of_tendsto_metrizable
      (f := fun n z => (t n)⁻¹ • (f (x + t n • b i) z - f x z))
    · exact fun n => measurable_const.smul ((h _).sub (h _))
    · exact tendsto_pi_nhds.mpr fun z =>
        (((hd z x).hasFDerivAt.hasLineDerivAt (b i)).tendsto_slope_zero).comp ht
  have hcon : Continuous (b.constrL : (Fin (Module.finrank ℝ E) → F) → E →L[ℝ] F) := by
    apply continuous_clm_apply.mpr
    intro y
    simp_rw [Module.Basis.constrL_apply]
    exact continuous_finsetSum _ fun i _ => continuous_const.smul (continuous_apply i)
  convert hcon.measurable.comp (Measurable.of_eval hm) using 1
  funext z
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro i
  exact (Module.Basis.constrL_basis b (fun i => fderiv ℝ (fun y => f y z) x (b i)) i).symm

private theorem measurable_spatialJets {E F Ω : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    [MeasurableSpace Ω] (f : E → Ω → F) (h : ∀ y, Measurable (f y))
    (hd : ∀ z, ContDiff ℝ ∞ (fun y => f y z)) (r : ℕ) (x : E) :
    Measurable (fun z => iteratedFDeriv ℝ r (fun y => f y z) x) := by
  induction r generalizing x with
  | zero =>
    simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
      (continuousMultilinearCurryFin0 ℝ E F).symm.continuous.measurable.comp (h x)
  | succ r ih =>
    simp_rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_def]
    apply (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r+1) => E) F).symm.continuous.measurable.comp
    exact measurable_spatialFDeriv _ ih
      (fun z => ((hd z).iteratedFDeriv_right (m := ∞) (by simp)).differentiable (by simp)) x

private theorem rowEnergy_affine {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) :
    WithLp.toLp 2 (rowEnergy R g x) = WithLp.toLp 2 (rowEnergy R 0 x) + rowBondLinear R g := by
  ext σ
  change rowEnergy R g x σ = rowEnergy R 0 x σ + rowBondLinear R g σ
  have h := rowBondLinear_add R g σ
  simp only [rowEnergy, Pi.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, zero_add] at h ⊢
  rw [add_assoc]
  exact congrArg ((∑ i, x i * Paper.spinSign (σ i)) + ·) h

private theorem rowPotential_spatialJets {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a : Level) (x : Fin m → ℝ) :
    ContDiff ℝ ∞ (fun g => rowPotential R g a x) ∧
      ∀ r : ℕ, 1 ≤ r → ∀ g, ‖iteratedFDeriv ℝ r (fun y => rowPotential R y a x) g‖ ≤
        finiteStateSpatialJetBound (Configuration m) m r * ‖rowBondLinear R‖ ^ r := by
  let U := energyPotential R a
  let H := WithLp.toLp 2 (rowEnergy R 0 x)
  let L := rowBondLinear R
  have he : (fun g => rowPotential R g a x) = (fun H' => U (H + H')) ∘ L := by
    funext g
    rw [rowPotential_eq_energyPotential, rowEnergy_affine]
    rfl
  obtain ⟨hU,hUb⟩ := energyPotential_smooth_bound R (fun i => (hR.2.2.2 i).2.1) a
  have hs : ContDiff ℝ ∞ (fun H' => U (H + H')) :=
    hU.comp (contDiff_const.add contDiff_id)
  rw [he]
  refine ⟨hs.comp L.contDiff, fun r hr g => ?_⟩
  rw [L.iteratedFDeriv_comp_right hs g (by simp), iteratedFDeriv_comp_add_left]
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (by simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      mul_le_mul_of_nonneg_right (hUb r hr (H + L g)) (pow_nonneg (norm_nonneg _) r))

private def SpatialJets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : ℕ → ℝ) (f : E → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ r : ℕ, 1 ≤ r → ∀ x, ‖iteratedFDeriv ℝ r f x‖ ≤ C r

namespace SpatialJets

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C B : ℕ → ℝ} {f g : E → ℝ}

private theorem weaken (h : SpatialJets C f) (hB : ∀ r, 1 ≤ r → C r ≤ B r) : SpatialJets B f :=
  ⟨h.1, fun r hr x => (h.2 r hr x).trans (hB r hr)⟩

private theorem add (hf : SpatialJets C f) (hg : SpatialJets B g) :
    SpatialJets (fun r => C r + B r) (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun r hr x => ?_⟩
  change ‖iteratedFDeriv ℝ r (f + g) x‖ ≤ _
  rw [iteratedFDeriv_add (hf.1.of_le (by simp)) (hg.1.of_le (by simp)), Pi.add_apply]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 r hr x) (hg.2 r hr x))

private theorem sub (hf : SpatialJets C f) (hg : SpatialJets B g) :
    SpatialJets (fun r => C r + B r) (fun x => f x - g x) := by
  refine ⟨hf.1.sub hg.1, fun r hr x => ?_⟩
  change ‖iteratedFDeriv ℝ r (f - g) x‖ ≤ _
  rw [iteratedFDeriv_sub (hf.1.of_le (by simp)) (hg.1.of_le (by simp)), Pi.sub_apply]
  exact (norm_sub_le _ _).trans (add_le_add (hf.2 r hr x) (hg.2 r hr x))

private theorem mul (hf : SpatialJets C f) {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ 1)
    : SpatialJets C (fun x => c * f x) := by
  let L := c • ContinuousLinearMap.id ℝ ℝ
  refine ⟨contDiff_const.mul hf.1, fun r hr x => ?_⟩
  change ‖iteratedFDeriv ℝ r (L ∘ f) x‖ ≤ _
  have hLn : ‖L‖ ≤ c := by simp [L, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
  exact (L.norm_iteratedFDeriv_comp_left hf.1.contDiffAt
    (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))).trans <|
    (mul_le_mul (hLn.trans hc') (hf.2 r hr x) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

private theorem integral {Ω : Type} [MeasurableSpace Ω] [FiniteDimensional ℝ E]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : E → Ω → ℝ)
    (hm : ∀ g, Measurable (F g)) (hF : ∀ z, SpatialJets C (fun g => F g z))
    (hB : ∃ A, 0 ≤ A ∧ ∀ g z, ‖F g z‖ ≤ A * (1 + ‖g‖)) :
    SpatialJets (fun r => C r * μ.real univ) (fun g => ∫ z, F g z ∂μ) := by
  obtain ⟨A,hA,hAb⟩ := hB
  have hD (N : ℕ) : ∀ z, ContDiff ℝ N (fun g => F g z) := fun z => (hF z).1.of_le (by simp)
  have hM (N : ℕ) : ∀ r ≤ N, ∀ g, AEStronglyMeasurable
      (fun z => iteratedFDeriv ℝ r (fun u => F u z) g) μ :=
    fun r _ g => (measurable_spatialJets F hm (fun z => (hF z).1) r g).aestronglyMeasurable
  have hDom (N : ℕ) (g : E) : ∃ s ∈ 𝓝 g, ∃ H : ℕ → Ω → ℝ,
      (∀ j ≤ N, Integrable (H j) μ) ∧ ∀ j ≤ N, ∀ u ∈ s, ∀ z,
        ‖iteratedFDeriv ℝ j (fun y => F y z) u‖ ≤ H j z := by
    refine ⟨Metric.ball g 1, Metric.ball_mem_nhds g zero_lt_one,
      fun j _ => if j = 0 then A * (2 + ‖g‖) else C j, fun _ _ => integrable_const _, ?_⟩
    intro j _ u hu z
    rcases j with _ | j
    · simp only [norm_iteratedFDeriv_zero, ite_true]
      have hn := (norm_le_norm_sub_add u g).trans (add_le_add_left
        (show ‖u-g‖ ≤ 1 by simpa only [dist_eq_norm] using (Metric.mem_ball.mp hu).le) _)
      exact (hAb u z).trans (mul_le_mul_of_nonneg_left (by linarith) hA)
    · simpa only [Nat.succ_ne_zero, ite_false] using (hF z).2 (j+1) (by omega) u
  refine ⟨contDiff_infty.mpr fun N => contDiff_integral_of_dominated_derivatives N μ F
    (hD N) (hM N) (hDom N), fun r hr g => ?_⟩
  rw [iteratedFDeriv_integral_of_dominated_derivatives r μ F (hD r) (hM r) (hDom r) r le_rfl g]
  exact norm_integral_le_of_norm_le_const (.of_forall fun z => (hF z).2 r hr g)

end SpatialJets

private def rowJetBound {m : ℕ} (R : CascadeRow m) (r : ℕ) : ℝ :=
  finiteStateSpatialJetBound (Configuration m) m r * ‖rowBondLinear R‖ ^ r + ‖rowBondLinear R‖

private theorem rowJetBound_nonneg {m : ℕ} (R : CascadeRow m) (r : ℕ) : 0 ≤ rowJetBound R r := by
  unfold rowJetBound
  positivity [finiteStateSpatialJetBound_nonneg (Configuration m) m r]

private theorem potential_jets {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a : Level) (x : Fin m → ℝ) : SpatialJets (rowJetBound R) (fun g => rowPotential R g a x) :=
  (show SpatialJets _ _ from rowPotential_spatialJets R hR a x).weaken fun _ _ =>
    le_add_of_nonneg_right (norm_nonneg _)

private theorem energy_jets {m : ℕ} (R : CascadeRow m) (x : Fin m → ℝ) (σ : Configuration m) :
    SpatialJets (rowJetBound R) (fun g => rowEnergy R g x σ) := by
  let L := (EuclideanSpace.proj (𝕜 := ℝ) σ).comp (rowBondLinear R)
  have he : (fun g => rowEnergy R g x σ) = fun g => rowEnergy R 0 x σ + L g := by
    funext g
    exact congrArg (fun z : FiniteStateField (Configuration m) => z σ) (rowEnergy_affine R g x)
  have hLn : ‖L‖ ≤ ‖rowBondLinear R‖ := by
    have hp : ‖EuclideanSpace.proj (𝕜 := ℝ) σ‖ ≤ 1 :=
      ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun y => by
        rw [one_mul]
        exact PiLp.norm_apply_le y σ)
    apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
    apply (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans_eq
    exact one_mul _
  rw [he]
  have d : fderiv ℝ (fun g => rowEnergy R 0 x σ + L g) = fun _ => L :=
    funext fun g => (L.hasFDerivAt.const_add _).fderiv
  refine ⟨contDiff_const.add L.contDiff, fun r hr g => ?_⟩
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  cases n with
  | zero =>
    rw [norm_iteratedFDeriv_one, d]
    exact hLn.trans (le_add_of_nonneg_left (by
      positivity [finiteStateSpatialJetBound_nonneg (Configuration m) m 1]))
  | succ n =>
    rw [← norm_iteratedFDeriv_fderiv, d, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n)]
    simpa only [Pi.zero_apply, norm_zero] using rowJetBound_nonneg R (n+1+1)

set_option maxHeartbeats 1500000 in
private theorem edgeLogWeight_jets {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
    SpatialJets (fun r => 3 * rowJetBound R r) (fun g => edgeLogWeight R g a b x w) := by
  by_cases hab : a = b
  · simp only [edgeLogWeight, hab, ite_true]
    exact ⟨contDiff_const, fun r hr g => by
      rw [iteratedFDeriv_const_of_ne (by omega : r ≠ 0)]
      simpa only [Pi.zero_apply, norm_zero] using
        mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) (rowJetBound_nonneg R r)⟩
  let ν := (QuantitativeFollowup.parisiFreeMeasure R.μ R.s).restrict (Ioo a b)
  let F (g : Couplings m) (q : Level) := rowPotential R g q (edgeField R a x w q)
  have hm (g : Couplings m) : Measurable (F g) := by
    refine (Marked.measurable_rowPotential R (row_clock_measurable hR)).comp
      (f := fun q : Level => (g,q,edgeField R a x w q)) ?_
    refine measurable_const.prodMk (measurable_id.prodMk ?_)
    exact
      ((SKUpper.measurable_edgeField R (row_clock_measurable hR)).comp
        (f := fun q : Level => (a,x,w,q))
        (measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk measurable_id))))
  choose K hK using fun i => (hR.2.2.2 i).2.2
  let A := |rowPotentialConst R K| + ‖rowBondLinear R‖ + ‖rowFieldEnergy m‖ * (‖x‖ + rowNoiseSize R w)
  have hA : 0 ≤ A := by dsimp [A]; positivity [rowNoiseSize_nonneg R w]
  have hAb (g : Couplings m) (q : Level) : ‖F g q‖ ≤ A * (1 + ‖g‖) := by
    rw [Real.norm_eq_abs]
    have h := rowPotential_abs_bound R hR K hK g q (edgeField R a x w q)
    have hField := mul_le_mul_of_nonneg_left (norm_edgeField_le R hR a q x w)
      (norm_nonneg (rowFieldEnergy m))
    have hc : ‖rowBondLinear R‖ ≤ A := by
      dsimp [A]
      linarith [abs_nonneg (rowPotentialConst R K), show 0 ≤ ‖rowFieldEnergy m‖ * (‖x‖ + rowNoiseSize R w) by
        positivity [rowNoiseSize_nonneg R w]]
    dsimp [F]
    calc
      _ ≤ A + A * ‖g‖ := by
        linarith [le_abs_self (rowPotentialConst R K), mul_le_mul_of_nonneg_right hc (norm_nonneg g),
          norm_nonneg (rowBondLinear R)]
      _ = _ := by ring
  have hm₀ : ν.real univ ≤ 1 := by
    rw [measureReal_restrict_apply_univ]
    apply (measureReal_mono (subset_univ _)).trans
    rw [measureReal_def, QuantitativeFollowup.parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hR.1.2.le)]
    linarith [hR.1.1]
  have hi := (SpatialJets.integral ν F hm (fun q => potential_jets R hR q _) ⟨A,hA,hAb⟩).weaken
    (fun r _ => (mul_le_mul_of_nonneg_left hm₀ (rowJetBound_nonneg R r)).trans_eq (mul_one _))
  have h₁ := (potential_jets R hR b (edgeField R a x w b)).mul
    (c := (R.μ : Measure Level).real (Iio b)) measureReal_nonneg measureReal_le_one
  have h₂ := (potential_jets R hR a x).mul (Paper.parisiCDF_nonneg R.μ a)
    (Paper.parisiCDF_le_one R.μ a)
  simpa only [edgeLogWeight, ite_eq_right hab] using ((h₁.sub h₂).sub hi).weaken
    (B := fun r => 3 * rowJetBound R r) (fun r _ => by ring_nf; exact le_rfl)

private def continuationJetFactor {d : ℕ} (T : FiniteTerminalGenealogy d) : ℝ :=
  match T with
  | .leaf => 2
  | .fork U V => continuationJetFactor U + continuationJetFactor V
  | .advance U => 3 + continuationJetFactor U

private theorem continuationJetFactor_nonneg {d : ℕ} (T : FiniteTerminalGenealogy d) :
    0 ≤ continuationJetFactor T := by
  induction T with
  | leaf => norm_num [continuationJetFactor]
  | fork U V hU hV => exact add_nonneg hU hV
  | advance U hU => exact add_nonneg (by norm_num) hU

private theorem positive_rowTreeWeight {m d : ℕ} (R : CascadeRow m) (g : Couplings m)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) (x : Fin m → ℝ)
    (w : Records (VectorBrownianSample m) (Configuration m) T) :
    0 < rowTreeWeight R g q T x w := by
  induction T generalizing x with
  | leaf => exact div_pos (Real.exp_pos _) (rowPartition_pos R g x)
  | fork U V hU hV => exact mul_pos (hU x w.1) (hV x w.2)
  | advance U hU => exact mul_pos (Real.exp_pos _) (hU _ w.2)

private theorem continuation_weight_jets {m d : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    (q : ℕ → Level) (T : FiniteTerminalGenealogy d) (x : Fin m → ℝ)
    (w : Records (VectorBrownianSample m) (Configuration m) T) :
    SpatialJets (fun r => continuationJetFactor T * rowJetBound R r)
      (fun g => Real.log (rowTreeWeight R g q T x w)) := by
  induction T generalizing x with
  | leaf =>
    simp_rw [rowTreeWeight, rowGibbsWeight, Real.log_div (Real.exp_pos _).ne'
      (rowPartition_pos R _ _).ne', Real.log_exp, ← rowPotential_terminal]
    exact ((energy_jets R x w).sub (potential_jets R hR 1 x)).weaken
      (fun r _ => by simp only [continuationJetFactor]; ring_nf; exact le_rfl)
  | fork U V hU hV =>
    simp_rw [rowTreeWeight, Real.log_mul (positive_rowTreeWeight R _ q U x w.1).ne'
      (positive_rowTreeWeight R _ q V x w.2).ne']
    exact ((hU x w.1).add (hV x w.2)).weaken (fun r _ => by
      simp only [continuationJetFactor]; ring_nf; exact le_rfl)
  | @advance d U hU =>
    simp_rw [rowTreeWeight, Real.log_mul (Real.exp_pos _).ne'
      (positive_rowTreeWeight R _ q U _ w.2).ne', Real.log_exp]
    exact ((edgeLogWeight_jets R hR (q (d+1)) (q d) x w.1).add (hU _ w.2)).weaken
      (fun r _ => by simp only [continuationJetFactor]; ring_nf; exact le_rfl)

private def readSpins (D : Trial) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (w : Records (VectorBrownianSample ((D.N-1)+2)) (SourceSpin D) G.tree) : ℝ :=
  P (fun i => spinAt (G.labels i) w)

private theorem measurable_readSpins (D : Trial) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k) :
    Measurable (readSpins D G P) :=
  Measurable.of_discrete.comp (Measurable.of_eval fun i => measurable_observationLeafSpin G.tree (G.labels i))

private def conditionalSpinTest (D : Trial) (R : CascadeRow ((D.N-1)+2)) {k : ℕ}
    (G : OriginalTree k) (P : SourceTest D k) (g : Couplings ((D.N-1)+2)) : ℝ :=
  ∫ w, readSpins D G P w ∂treeContinuation R g G.level G.tree 0

set_option maxHeartbeats 1200000 in
private theorem conditionalSpinTest_jets (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k) (N : ℕ) :
    let A := ∑ σ, |P σ|
    let B := 1 + ∑ r ∈ Finset.range (N+2), continuationJetFactor G.tree * rowJetBound R r
    ContDiff ℝ N (conditionalSpinTest D R G P) ∧
      ∀ r ≤ N, ∀ g, ‖iteratedFDeriv ℝ r (conditionalSpinTest D R G P) g‖ ≤
        exponentialObservableJetCoefficient r B * A := by
  classical
  intro A B
  let m := (D.N-1)+2
  let T := G.tree
  let q := G.level
  let μ := referenceContinuation m T
  let L := fun g w => Real.log (rowTreeWeight R g q T 0 w)
  let v := fun (_ : Couplings m) w => readSpins D G P w
  let _ : IsFiniteMeasure μ := finite_referenceContinuation T
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hV (w) : ‖v 0 w‖ ≤ A :=
    Finset.single_le_sum (fun σ _ => abs_nonneg (P σ)) (Finset.mem_univ _)
  have hL (w) := continuation_weight_jets R hR q T 0 w
  have hm (g : Couplings m) : Measurable (fun w => rowTreeWeight R g q T 0 w) :=
    measurable_rowTreeWeight R hR q T measurable_const measurable_const measurable_id
  have hp (g : Couplings m) (w) : 0 < rowTreeWeight R g q T 0 w := positive_rowTreeWeight R g q T 0 w
  have he (g : Couplings m) (w) : Real.exp (L g w) = rowTreeWeight R g q T 0 w :=
    Real.exp_log (hp g w)
  have hMeasure (g : Couplings m) : IsProbabilityMeasure
      (μ.withDensity (fun w => ENNReal.ofReal (rowTreeWeight R g q T 0 w))) := by
    rw [← treeContinuation_eq_density R hR]
    exact ((normalizedRowLawsV3.1 _ R hR).2.2.2.1 _ q T).2 G.schedule.2.1 G.schedule.1 g 0
  have hmass (g : Couplings m) : ∫⁻ w, ENNReal.ofReal (rowTreeWeight R g q T 0 w) ∂μ = 1 := by
    have := (hMeasure g).measure_univ
    rwa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at this
  have hi (g : Couplings m) : Integrable (fun w => rowTreeWeight R g q T 0 w) μ := by
    have h := integrable_toReal_of_lintegral_ne_top (hm g).ennreal_ofReal.aemeasurable (by rw [hmass]; simp)
    exact h.congr (.of_forall fun w => ENNReal.toReal_ofReal (hp g w).le)
  have hW (g : Couplings m) : ∫ w, rowTreeWeight R g q T 0 w ∂μ = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun w => (hp g w).le) (hm g).aestronglyMeasurable, hmass]
    exact ENNReal.toReal_one
  have hSummand (r : ℕ) : 0 ≤ continuationJetFactor T * rowJetBound R r :=
    mul_nonneg (continuationJetFactor_nonneg T) (rowJetBound_nonneg R r)
  have hB : 1 ≤ B := le_add_of_nonneg_right (Finset.sum_nonneg fun r _ => hSummand r)
  have hBb (r : ℕ) (hr : r ≤ N+1) : continuationJetFactor T * rowJetBound R r ≤ B :=
    (Finset.single_le_sum (fun r _ => hSummand r) (Finset.mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left zero_le_one)
  have hh (r : ℕ) (hr : 1 ≤ r) (hrN : r ≤ N) (g) (w) :
      ‖iteratedFDeriv ℝ r (fun y => L y w) g‖ ≤ B^r :=
    ((hL w).2 r hr g).trans ((hBb r (by omega)).trans (le_self_pow₀ hB (by omega)))
  have hLip (w) : LipschitzWith B.toNNReal (fun g => L g w) := by
    apply lipschitzWith_of_nnnorm_fderiv_le ((hL w).1.differentiable (by simp))
    intro g
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ (zero_le_one.trans hB),
      ← norm_iteratedFDeriv_one]
    exact ((hL w).2 1 le_rfl g).trans (hBb 1 (by omega))
  have hMeas (j : ℕ) (g : Couplings m) : AEStronglyMeasurable
      (fun w => iteratedFDeriv ℝ j (fun y => Real.exp (L y w) • v y w) g) μ :=
    (measurable_spatialJets _ (fun g => ((hm g).log.exp).mul (measurable_readSpins D G P))
      (fun w => (hL w).1.exp.smul contDiff_const) j g).aestronglyMeasurable
  have eq : conditionalSpinTest D R G P = fun g => ∫ w, Real.exp (L g w) • v g w ∂μ := by
    funext g
    unfold conditionalSpinTest
    rw [treeContinuation_eq_density R hR,
      integral_withDensity_eq_integral_toReal_smul (hm g).ennreal_ofReal
        (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (.of_forall fun w => by
      simp only [he, ENNReal.toReal_ofReal (hp g w).le]; rfl)
  rw [eq]
  refine exponentialParameterizedExpectation_jets N μ L v B A (fun _ => A) (zero_le_one.trans hB)
    (fun _ => hA) (fun w => (hL w).1.of_le (by simp)) (fun _ => contDiff_const)
    ⟨B.toNNReal,hLip⟩ hh ?_ (fun j _ g => hMeas j g) ?_ ?_
  · intro r _ g w
    rcases r with _ | r
    · simpa only [norm_iteratedFDeriv_zero, pow_zero, mul_one] using hV w
    · rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r), Pi.zero_apply, norm_zero]
      positivity
  · intro g
    simpa only [he] using (hi g).mul_const A
  · intro g
    simp only [he, integral_mul_const, hW, one_mul, le_rfl]

private theorem conditionalSpinTest_reference (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (g : Couplings ((D.N-1)+2)) :
    conditionalSpinTest D R G P g = ∫ w, rowTreeWeight R g G.level G.tree 0 w * readSpins D G P w
      ∂referenceContinuation ((D.N-1)+2) G.tree := by
  have hm : Measurable (fun w => rowTreeWeight R g G.level G.tree 0 w) :=
    measurable_rowTreeWeight R hR G.level G.tree (measurable_const (a := g))
      (measurable_const (a := 0)) measurable_id
  unfold conditionalSpinTest
  rw [treeContinuation_eq_density R hR,
    integral_withDensity_eq_integral_toReal_smul hm.ennreal_ofReal
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact .of_forall fun w => by
    simp only [ENNReal.toReal_ofReal (positive_rowTreeWeight R g G.level G.tree 0 w).le, smul_eq_mul]

set_option maxHeartbeats 1000000 in
private theorem tendsto_conditionalSpinTest (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    {fixed : Set Level} (M : RetainedMesh fixed) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (g : Couplings ((D.N-1)+2)) :
    Tendsto (fun j => conditionalSpinTest D (M.row R j) (M.tree G j) P g) atTop
      (𝓝 (conditionalSpinTest D R G P g)) := by
  classical
  let C := ∑ σ, |P σ|
  have hC (w) : ‖readSpins D G P w‖ ≤ C :=
    Finset.single_le_sum (fun σ _ => abs_nonneg (P σ)) (Finset.mem_univ _)
  choose K hK using fun i => (hR.2.2.2 i).2.2
  let A := (treeAdvanceCount G.tree : ℝ) * (3 * rowGrowth R K)
  let B := fun w => (Real.exp (A * (1 + ‖g‖)) * C) * Real.exp (A * treeNoiseSize R G.tree w)
  rw [conditionalSpinTest_reference D R hR]
  have eq (j : ℕ) := conditionalSpinTest_reference D (M.row R j) (admissible_rounded R hR M j)
    (M.tree G j) P g
  simp_rw [eq]
  apply tendsto_integral_filter_of_dominated_convergence B
  · refine .of_forall fun j => ?_
    exact ((measurable_rowTreeWeight _ (admissible_rounded R hR M j) ((M.tree G j).level) G.tree
      (measurable_const (a := g)) (measurable_const (a := 0)) measurable_id).mul
      (measurable_readSpins D G P)).aestronglyMeasurable
  · refine .of_forall fun j => .of_forall fun w => ?_
    have h := rowTreeWeight_le (M.row R j) (admissible_rounded R hR M j) K hK g
      (M.round j ∘ G.level) G.tree 0 w
    rw [treeNoiseSize_rounded] at h
    change rowTreeWeight (M.row R j) g (M.round j ∘ G.level) G.tree 0 w ≤
      Real.exp (A * (1 + ‖g‖ + ‖(0 : Fin ((D.N-1)+2) → ℝ)‖ + treeNoiseSize R G.tree w)) at h
    rw [norm_zero, add_zero, mul_add, Real.exp_add] at h
    change ‖rowTreeWeight (M.row R j) g (M.round j ∘ G.level) G.tree 0 w * readSpins D G P w‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (positive_rowTreeWeight _ _ _ _ _ _).le]
    exact (mul_le_mul h (hC w) (norm_nonneg _) (by positivity)).trans_eq (by dsimp [B]; ring)
  · exact (integrable_exp_treeNoiseSize R G.tree A).const_mul _
  · exact .of_forall fun w => (tendsto_rowTreeWeight_rounded R hR M g G.level G.schedule.1 G.tree w
      (tendsto_const_nhds (x := (0 : Fin ((D.N-1)+2) → ℝ)))).mul_const _

private def rootLogWeight {m : ℕ} (R : CascadeRow m) (g : Couplings m) : ℝ :=
  R.s * rowPotential R g 0 0

private def weightedSpinTest (D : Trial) (R : CascadeRow ((D.N-1)+2)) {k : ℕ}
    (G : OriginalTree k) (P : SourceTest D k) (g : Couplings ((D.N-1)+2)) : ℝ :=
  Real.exp (rootLogWeight R g) * conditionalSpinTest D R G P g

set_option maxHeartbeats 800000 in
private theorem rowTestValue_eq_rootExpectation (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R)
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k) :
    rowTestValue D R G P = ∫ g, conditionalSpinTest D R G P g ∂rowRoot R := by
  classical
  let m := (D.N-1)+2
  let T := G.tree
  let F := readSpins D G P
  have hK := (normalizedRowLawsV3.1 m R hR).2.2.2.1 G.depth G.level T
  have hg : Measurable (fun g : Couplings m => (g, (0 : Fin m → ℝ))) :=
    measurable_id.prodMk measurable_const
  let K : ProbabilityTheory.Kernel (Couplings m)
      (Records (VectorBrownianSample m) (Configuration m) T) :=
    ⟨fun g => treeContinuation R g G.level T 0, hK.1.comp hg⟩
  let _ : IsMarkovKernel K := ⟨fun g => hK.2 G.schedule.2.1 G.schedule.1 g 0⟩
  let _ : IsProbabilityMeasure (rowRoot R) := (normalizedRowLawsV3.1 m R hR).1
  have h : rawLaw R G.level T = rowRoot R ⊗ₘ K := by
    rw [measure_compProd_eq_bind_record]
    rfl
  have hf : Measurable F := measurable_readSpins D G P
  let C := ∑ σ, |P σ|
  have hB (w : Records (VectorBrownianSample m) (Configuration m) T) : ‖F w‖ ≤ C :=
    Finset.single_le_sum (fun σ _ => abs_nonneg (P σ)) (Finset.mem_univ _)
  have hi : Integrable (fun z => F z.2) (rowRoot R ⊗ₘ K) :=
    Integrable.of_bound (hf.comp measurable_snd).aestronglyMeasurable C (.of_forall fun z => hB z.2)
  change (∫ y, F y.2 ∂rawLaw R G.level T) = _
  rw [h]
  exact Measure.integral_compProd hi

private theorem rowTestValue_eq_weighted (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k) :
    rowTestValue D R G P = (∫ g, weightedSpinTest D R G P g ∂couplingLaw _) / rootNormalizer R := by
  let m := (D.N-1)+2
  rw [rowTestValue_eq_rootExpectation D R hR]
  change (∫ g, conditionalSpinTest D R G P g ∂(couplingLaw m).withDensity
    (fun g => ENNReal.ofReal (oldWeight R g))) = _
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_oldWeight R hR).ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_div]
  apply integral_congr_ae
  exact .of_forall fun g => by
    change (ENNReal.ofReal (oldWeight R g)).toReal • conditionalSpinTest D R G P g =
      weightedSpinTest D R G P g / rootNormalizer R
    rw [ENNReal.toReal_ofReal (oldWeight_nonneg R hR g), smul_eq_mul]
    exact div_mul_eq_mul_div _ _ _

private theorem rootLogWeight_jets {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R) :
    SpatialJets (rowJetBound R) (rootLogWeight R) :=
  (potential_jets R hR 0 0).mul hR.1.1.le hR.1.2.le

private theorem conditionalSpinTest_smooth (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) {k : ℕ} (G : OriginalTree k) (P : SourceTest D k) :
    ContDiff ℝ ∞ (conditionalSpinTest D R G P) :=
  contDiff_infty.mpr fun N => (conditionalSpinTest_jets D R hR G P N).1

private theorem diagonal_iteratedDeriv {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (hF : ContDiff ℝ ∞ F) (y v : E) (r : ℕ) :
    iteratedDeriv r (fun t : ℝ => F (y + t • v)) 0 =
      iteratedFDeriv ℝ r F y (fun _ => v) := by
  let L := ContinuousLinearMap.toSpanSingleton ℝ v
  have e : (fun t : ℝ => F (y + t • v)) = (fun z => F (y+z)) ∘ L := rfl
  have hs : ContDiff ℝ ∞ (fun z => F (y+z)) := hF.comp (contDiff_const.add contDiff_id)
  rw [e, iteratedDeriv_eq_iteratedFDeriv,
    L.iteratedFDeriv_comp_right hs 0
      (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω)), map_zero, iteratedFDeriv_comp_add_left, add_zero]
  simp [L, ContinuousMultilinearMap.compContinuousLinearMap_apply]

private def diagonalHessian {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (g v : E) : ℝ := fderiv ℝ (fderiv ℝ F) g v v

private theorem diagonalHessian_eq {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (hF : ContDiff ℝ ∞ F) (g v : E) :
    diagonalHessian F g v = iteratedFDeriv ℝ 2 F g (fun _ => v) := by
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 F) g :=
    ((hF.iteratedFDeriv_right (m := ∞) (by simp)).differentiable (by simp)) g
  rw [show (2 : ℕ) = 1+1 from rfl, hd.iteratedFDeriv_succ_apply_left']
  simp only [iteratedFDeriv_one_apply, Fin.tail]
  rw [fderiv_clm_apply ((hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) g)
    (differentiableAt_const v)]
  simp [diagonalHessian]

private theorem exp_mul_second (L F : ℝ → ℝ) (hL : ContDiff ℝ ∞ L)
    (hF : ContDiff ℝ ∞ F) :
    iteratedDeriv 2 (fun t => Real.exp (L t) * F t) 0 =
      Real.exp (L 0) * (iteratedDeriv 2 F 0 + 2 * deriv L 0 * deriv F 0 +
        ((deriv L 0)^2 + iteratedDeriv 2 L 0) * F 0) := by
  have dL (t : ℝ) := (hL.differentiable (by simp) t).hasDerivAt
  have dF (t : ℝ) := (hF.differentiable (by simp) t).hasDerivAt
  have ddL := ((contDiff_infty_iff_deriv.mp hL).2.differentiable (by simp) 0).hasDerivAt
  have ddF := ((contDiff_infty_iff_deriv.mp hF).2.differentiable (by simp) 0).hasDerivAt
  have h : deriv (fun t => Real.exp (L t) * F t) =
      fun t => Real.exp (L t) * (deriv L t * F t + deriv F t) := by
    funext t
    change deriv ((fun t => Real.exp (L t)) * F) t = _
    rw [((dL t).exp.mul (dF t)).deriv]
    ring
  simp only [iteratedDeriv_succ, iteratedDeriv_zero, h]
  change deriv ((fun t => Real.exp (L t)) * (deriv L * F + deriv F)) 0 = _
  rw [((dL 0).exp.mul ((ddL.mul (dF 0)).add ddF)).deriv]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

private theorem tendsto_exp_mul_diagonalHessian {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L F : ℕ → E → ℝ) (l f : E → ℝ) (g v : E)
    (hL : ∀ j, ContDiff ℝ ∞ (L j)) (hF : ∀ j, ContDiff ℝ ∞ (F j))
    (hl : ContDiff ℝ ∞ l) (hf : ContDiff ℝ ∞ f)
    (tL : ∀ r, Tendsto (fun j => iteratedFDeriv ℝ r (L j) g) atTop (𝓝 (iteratedFDeriv ℝ r l g)))
    (tF : ∀ r, Tendsto (fun j => iteratedFDeriv ℝ r (F j) g) atTop (𝓝 (iteratedFDeriv ℝ r f g))) :
    Tendsto (fun j => diagonalHessian (fun y => Real.exp (L j y) * F j y) g v) atTop
      (𝓝 (diagonalHessian (fun y => Real.exp (l y) * f y) g v)) := by
  let ℓ (j : ℕ) (t : ℝ) := L j (g + t • v)
  let J (j : ℕ) (t : ℝ) := F j (g + t • v)
  let ℓ₀ (t : ℝ) := l (g + t • v)
  let J₀ (t : ℝ) := f (g + t • v)
  have hline : ContDiff ℝ ∞ (fun t : ℝ => g + t • v) := by fun_prop
  have hL' r : Tendsto (fun j => iteratedDeriv r (ℓ j) 0) atTop (𝓝 (iteratedDeriv r ℓ₀ 0)) := by
    simp_rw [ℓ, ℓ₀, diagonal_iteratedDeriv _ (hL _) g v, diagonal_iteratedDeriv _ hl g v]
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => E) ℝ
      (fun _ => v)).continuous.tendsto _).comp (tL r)
  have hF' r : Tendsto (fun j => iteratedDeriv r (J j) 0) atTop (𝓝 (iteratedDeriv r J₀ 0)) := by
    simp_rw [J, J₀, diagonal_iteratedDeriv _ (hF _) g v, diagonal_iteratedDeriv _ hf g v]
    exact ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin r => E) ℝ
      (fun _ => v)).continuous.tendsto _).comp (tF r)
  have hj (j : ℕ) := diagonal_iteratedDeriv (fun y => Real.exp (L j y) * F j y)
    ((hL j).exp.mul (hF j)) g v 2
  have hz := diagonal_iteratedDeriv (fun y => Real.exp (l y) * f y) (hl.exp.mul hf) g v 2
  simp_rw [diagonalHessian_eq _ ((hL _).exp.mul (hF _)), diagonalHessian_eq _ (hl.exp.mul hf), ← hj, ← hz]
  change Tendsto (fun j => iteratedDeriv 2 (fun t => Real.exp (ℓ j t) * J j t) 0) atTop
    (𝓝 (iteratedDeriv 2 (fun t => Real.exp (ℓ₀ t) * J₀ t) 0))
  have e (j : ℕ) := exp_mul_second (ℓ j) (J j) ((hL j).comp hline) ((hF j).comp hline)
  simp_rw [e, exp_mul_second ℓ₀ J₀ (hl.comp hline) (hf.comp hline)]
  have e₀ := (Real.continuous_exp.tendsto _).comp (hL' 0)
  have e₁ := ((hL' 1).const_mul (2:ℝ)).mul (hF' 1)
  have e₂ := (((hL' 1).pow 2).add (hL' 2)).mul (hF' 0)
  simpa only [iteratedDeriv_one, iteratedDeriv_zero, Function.comp_apply] using e₀.mul (((hF' 2).add e₁).add e₂)

private theorem tendsto_rootLogWeight {m : ℕ} (R : CascadeRow m) (hR : AdmissibleRow R)
    {fixed : Set Level} (M : RetainedMesh fixed) (g : Couplings m) :
    Tendsto (fun j => rootLogWeight (M.row R j) g) atTop (𝓝 (rootLogWeight R g)) := by
  have ht := tendsto_rowPotential_rounded R hR M g 0
    (tendsto_const_nhds (x := (0 : Fin m → ℝ)))
  simp only [M.zero] at ht
  exact ht.const_mul R.s

private theorem rounded_weightedSpinTest_limit (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) {fixed : Set Level} (M : RetainedMesh fixed) {k : ℕ}
    (G : OriginalTree k) (P : SourceTest D k) (g : Couplings ((D.N-1)+2)) :
    Tendsto (fun j => weightedSpinTest D (M.row R j) (M.tree G j) P g) atTop
      (𝓝 (weightedSpinTest D R G P g)) :=
  ((Real.continuous_exp.tendsto _).comp (tendsto_rootLogWeight R hR M g)).mul
    (tendsto_conditionalSpinTest D R hR M G P g)

private theorem rounded_weightedSpinTest_hessian (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) {fixed : Set Level} (M : RetainedMesh fixed) {k : ℕ}
    (G : OriginalTree k) (P : SourceTest D k) (g v : Couplings ((D.N-1)+2)) :
    Tendsto (fun j => diagonalHessian (weightedSpinTest D (M.row R j) (M.tree G j) P) g v) atTop
      (𝓝 (diagonalHessian (weightedSpinTest D R G P) g v)) := by
  classical
  let L := fun j => rootLogWeight (M.row R j)
  let F := fun j => conditionalSpinTest D (M.row R j) (M.tree G j) P
  let l := rootLogWeight R
  let f := conditionalSpinTest D R G P
  have hr (j : ℕ) := admissible_rounded R hR M j
  have hl (j : ℕ) := rootLogWeight_jets (M.row R j) (hr j)
  have hf (j : ℕ) := conditionalSpinTest_smooth D (M.row R j) (hr j) (M.tree G j) P
  obtain ⟨hls,hL⟩ := spatialJetLimits L l (rowJetBound R) (rowJetBound_nonneg R)
    (fun j => (hl j).1) (fun r hr j x => (hl j).2 r hr x) (tendsto_rootLogWeight R hR M)
  let A := ∑ σ, |P σ|
  let B (r : ℕ) := 1 + ∑ a ∈ Finset.range (r+2), continuationJetFactor G.tree * rowJetBound R a
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hB (r : ℕ) : 0 ≤ B r := add_nonneg zero_le_one
    (Finset.sum_nonneg fun a _ => mul_nonneg (continuationJetFactor_nonneg _) (rowJetBound_nonneg R a))
  let C (r : ℕ) := exponentialObservableJetCoefficient r (B r) * A
  obtain ⟨hfs,hF⟩ := spatialJetLimits F f C (fun r => by
    exact mul_nonneg (exponentialObservableJetCoefficient_nonneg _ _ (hB r)) hA) hf
    (fun r _ j x => (conditionalSpinTest_jets D (M.row R j) (hr j) (M.tree G j) P r).2 r le_rfl x)
    (tendsto_conditionalSpinTest D R hR M G P)
  exact tendsto_exp_mul_diagonalHessian L F l f g v (fun j => (hl j).1) hf hls hfs
    (fun r => hL r g) (fun r => hF r g)

private def oldGaussianMap (m : ℕ) : EuclideanSpace ℝ (Edge m) →L[ℝ] Couplings m :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Edge m => ℝ)).toContinuousLinearMap

private def gaussianSpinTest (D : Trial) (R : CascadeRow ((D.N-1)+2)) {k : ℕ}
    (G : OriginalTree k) (P : SourceTest D k) : EuclideanSpace ℝ (Edge ((D.N-1)+2)) → ℝ :=
  weightedSpinTest D R G P ∘ oldGaussianMap _

private def conditionalJetConstant (D : Trial) (R : CascadeRow ((D.N-1)+2)) {k : ℕ}
    (G : OriginalTree k) : ℝ :=
  1 + ∑ r ∈ Finset.range 4, continuationJetFactor G.tree * rowJetBound R r

private def spinJetRate (D : Trial) (R : CascadeRow ((D.N-1)+2)) : ℝ :=
  ‖rowBondLinear R‖ * ‖oldGaussianMap ((D.N-1)+2)‖

private def spinJetConstant (D : Trial) (R : CascadeRow ((D.N-1)+2)) {k : ℕ}
    (G : OriginalTree k) (P : SourceTest D k) (K : Fin ((D.N-1)+2) → ℝ≥0) : ℝ :=
  let B := 1 + rowJetBound R 1 + rowJetBound R 2
  let C := conditionalJetConstant D R G
  let A := ∑ σ, |P σ|
  (∑ r ∈ Finset.range 3, exponentialObservableJetCoefficient r B * ‖oldGaussianMap ((D.N-1)+2)‖^r) *
    ((∑ r ∈ Finset.range 3, exponentialObservableJetCoefficient r C) * A) *
      Real.exp |rowPotentialConst R K|

set_option maxHeartbeats 1800000 in
private theorem gaussianSpinTest_jets (D : Trial) (R : CascadeRow ((D.N-1)+2)) (hR : AdmissibleRow R)
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k) (K : Fin ((D.N-1)+2) → ℝ≥0)
    (hK : ∀ i, LipschitzWith (K i) (R.clock i)) :
    ContDiff ℝ ∞ (gaussianSpinTest D R G P) ∧
    0 ≤ spinJetConstant D R G P K ∧
    ∀ r ≤ 2, ∀ g, ‖iteratedFDeriv ℝ r (gaussianSpinTest D R G P) g‖ ≤
      spinJetConstant D R G P K * Real.exp (spinJetRate D R * ‖g‖) := by
  classical
  let m := (D.N-1)+2
  let L := rootLogWeight R
  let F := conditionalSpinTest D R G P
  let E := oldGaussianMap m
  let B := 1 + rowJetBound R 1 + rowJetBound R 2
  let C := conditionalJetConstant D R G
  let A := ∑ σ, |P σ|
  let V := (∑ i ∈ Finset.range 3, exponentialObservableJetCoefficient i C) * A
  have hA : 0 ≤ A := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hB : 1 ≤ B := by dsimp [B]; linarith [rowJetBound_nonneg R 1, rowJetBound_nonneg R 2]
  have hC : 0 ≤ C := add_nonneg zero_le_one (Finset.sum_nonneg fun i _ =>
    mul_nonneg (continuationJetFactor_nonneg G.tree) (rowJetBound_nonneg R i))
  have hV : 0 ≤ V := mul_nonneg
    (Finset.sum_nonneg fun i _ => exponentialObservableJetCoefficient_nonneg i C hC) hA
  have hL := rootLogWeight_jets R hR
  have hF := conditionalSpinTest_smooth D R hR G P
  have hs : ContDiff ℝ ∞ (weightedSpinTest D R G P) := hL.1.exp.mul hF
  have hWeight (r : ℕ) (hr : r ≤ 2) (g : Couplings m) :
      ‖iteratedFDeriv ℝ r (weightedSpinTest D R G P) g‖ ≤
        exponentialObservableJetCoefficient r B * (Real.exp (L g) * V) := by
    apply norm_iteratedFDeriv_exp_smul_observable_le 2 r L F (hL.1.of_le (by simp))
      (hF.of_le (by simp)) hr B V (zero_le_one.trans hB) hV
    · intro i hi hi2 z
      apply (hL.2 i hi z).trans
      have hbi : rowJetBound R i ≤ B := by
        interval_cases i <;> dsimp [B] <;>
          linarith [rowJetBound_nonneg R 1, rowJetBound_nonneg R 2]
      exact hbi.trans (le_self_pow₀ hB (by omega))
    · intro i hi g
      have h := (conditionalSpinTest_jets D R hR G P 2).2 i hi g
      apply h.trans
      calc
        _ ≤ V := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ => exponentialObservableJetCoefficient_nonneg j C hC)
            (Finset.mem_range.mpr (by omega))) hA
        _ ≤ _ := le_mul_of_one_le_right hV (one_le_pow₀ hB)
  have hSum (r : ℕ) : 0 ≤ exponentialObservableJetCoefficient r B * ‖E‖^r :=
    mul_nonneg (exponentialObservableJetCoefficient_nonneg r _ (zero_le_one.trans hB))
      (pow_nonneg (norm_nonneg _) _)
  refine ⟨hs.comp E.contDiff, ?_, fun r hr g => ?_⟩
  · exact mul_nonneg (mul_nonneg (Finset.sum_nonneg fun r _ => hSum r) hV) (Real.exp_nonneg _)
  change ‖iteratedFDeriv ℝ r (weightedSpinTest D R G P ∘ E) g‖ ≤ _
  rw [E.iteratedFDeriv_comp_right hs g (by simp : (r : ℕ∞ω) ≤ (∞ : ℕ∞ω))]
  have hmain := (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ (fun _ : Fin r => E)).trans
    (mul_le_mul_of_nonneg_right (hWeight r hr (E g)) (by positivity))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hmain
  have hLog : L (E g) ≤ |rowPotentialConst R K| + spinJetRate D R * ‖g‖ := by
    have hPot := rowPotential_abs_bound R hR K hK (E g) 0 0
    simp only [norm_zero, mul_zero, add_zero] at hPot
    have hS : R.s * rowPotential R (E g) 0 0 ≤ |rowPotential R (E g) 0 0| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) hR.1.1.le).trans
      ((mul_le_mul_of_nonneg_right hR.1.2.le (abs_nonneg _)).trans_eq (one_mul _))
    have hE := mul_le_mul_of_nonneg_left (E.le_opNorm g) (norm_nonneg (rowBondLinear R))
    dsimp [L,rootLogWeight,spinJetRate]
    linarith [le_abs_self (rowPotentialConst R K)]
  have hExp := Real.exp_le_exp.mpr hLog
  rw [Real.exp_add] at hExp
  apply hmain.trans
  calc
    _ = (exponentialObservableJetCoefficient r B * ‖E‖^r) * (Real.exp (L (E g)) * V) := by ring
    _ ≤ (∑ i ∈ Finset.range 3, exponentialObservableJetCoefficient i B * ‖E‖^i) *
        ((Real.exp |rowPotentialConst R K| * Real.exp (spinJetRate D R * ‖g‖)) * V) :=
      mul_le_mul (Finset.single_le_sum (fun i _ => hSum i) (Finset.mem_range.mpr (by omega)))
        (mul_le_mul_of_nonneg_right hExp hV) (mul_nonneg (Real.exp_nonneg _) hV)
        (Finset.sum_nonneg fun i _ => hSum i)
    _ = _ := by dsimp [spinJetConstant]; ring

private def selectedIncidentBonds (D : Trial) (color : Fin 2) (e : Edge ((D.N-1)+2)) : Bool :=
  decide (e.val.1.val < D.N - 1 ∧ e.val.2.val = D.N - 1 + color.val)

private theorem incident_bond_variance (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {x : ℝ} (hx : x ∈ Icc 0 1) (e : Edge ((D.N - 1) + 2)) :
    (incidentOnlyRow D ζ color x).bondVar e =
      (incidentOnlyRow D ζ color 1).bondVar e * (if selectedIncidentBonds D color e then x else 1) := by
  have self (u : ℝ) (hu : u ∈ Icc 0 1) : (sourceAxis ζ color u color : ℝ) = u := by
    simp [sourceAxis, sourceParameter, Set.projIcc_of_mem _ hu]
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have other (j : Fin 2) (hj : j ≠ color) (u : ℝ) : sourceAxis ζ color u j = ζ j :=
    Function.update_of_ne hj _ _
  by_cases he : e.val.2.val < D.N - 1
  · have hne : e.val.2.val ≠ D.N - 1 + color.val := by omega
    simp [incidentOnlyRow, twoProbeRow, selectedIncidentBonds, he, hne]
  by_cases hi : e.val.1.val < D.N - 1
  · let j : Fin 2 := ⟨e.val.2.val - (D.N - 1), by have := e.val.2.isLt; omega⟩
    have hj : D.N - 1 + j.val = e.val.2.val := by dsimp [j]; omega
    have hmask : e.val.2.val = D.N - 1 + color.val ↔ j = color := by
      rw [← hj, Nat.add_left_cancel_iff, Fin.val_inj]
    have hvariance (u : ℝ) : (incidentOnlyRow D ζ color u).bondVar e =
        (sourceAxis ζ color u j : ℝ) * incidentVariance D / (D.N - 1 : ℕ) := by
      simp only [incidentOnlyRow, twoProbeRow, ite_eq_right he, ite_eq_left hi]
      by_cases hj0 : j = 0
      · simp [← hj, hj0]
      · have hj1 : j = 1 := by omega
        simp [← hj, hj1]
    rw [hvariance x, hvariance 1]
    simp only [selectedIncidentBonds, hi, true_and, decide_eq_true_eq, hmask]
    by_cases h : j = color
    · rw [ite_eq_left h, h, self _ hx, self _ h1, one_mul]
      ring
    · rw [ite_eq_right h, other _ h x, other _ h 1, mul_one]
  · simp [incidentOnlyRow, twoProbeRow, selectedIncidentBonds, he, hi]

private theorem selectedScale_coordinate {I : Type} [Fintype I] [DecidableEq I]
    (p : I → Bool) (x : ℝ) (g : EuclideanSpace ℝ I) (i : I) :
    gaussianSelectedScale p x g i = (if p i then Real.sqrt x else 1) * g i := by
  rw [gaussianSelectedScale_apply]
  change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : I => ℝ) i) (∑ e,
    ((if p e then Real.sqrt x else 1) * g e) • EuclideanSpace.basisFun I ℝ e) = _
  simp only [map_sum, PiLp.proj_apply, PiLp.smul_apply, EuclideanSpace.basisFun_apply,
    PiLp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

private theorem energyLaw_congr {m : ℕ} {R S : CascadeRow m} {g h : Couplings m}
    (hμ : R.μ = S.μ) (hs : R.s = S.s) (hc : R.clock = S.clock)
    (hE : rowEnergy R g = rowEnergy S h) :
    rowPotential R g = rowPotential S h ∧ ∀ {d : ℕ} (q : ℕ → Level) (T : FiniteTerminalGenealogy d),
      treeContinuation R g q T = treeContinuation S h q T := by
  have he (a b : Level) (x : Fin m → ℝ) (w : VectorBrownianSample m) :
      edgeField R a x w b = edgeField S a x w b := by
    unfold edgeField
    rw [hc]
  have hG (a : Level) (n j : ℕ) : gridPotential R g a n j = gridPotential S h a n j := by
    induction j with
    | zero => simp only [gridPotential, hE]
    | succ j ih => simp only [gridPotential, hμ, he, ih]
  have hU : rowPotential R g = rowPotential S h := by
    funext a x
    simp only [rowPotential, hG]
  refine ⟨hU, ?_⟩
  intro d q T
  have he' (a b x) : freshEdge R g a b x = freshEdge S h a b x := by
    simp only [freshEdge, hμ, hs, he, hU]
  induction T with
  | leaf => simp only [treeContinuation, rowGibbs, hE]
  | fork T U ihT ihU => simp only [treeContinuation, ihT, ihU]
  | advance T ih => simp only [treeContinuation, he', he, ih]

set_option maxHeartbeats 1200000 in
private theorem incident_value_eq_selected (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    {R S : CascadeRow ((D.N-1)+2)} {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    {x : ℝ} (hx : x ∈ Icc 0 1) (hR : AdmissibleRow R) (hS : AdmissibleRow S)
    (hμ : R.μ = S.μ) (hs : R.s = S.s) (hc : R.clock = S.clock)
    (hRx : R.bondVar = (incidentOnlyRow D ζ color x).bondVar)
    (hS1 : S.bondVar = (incidentOnlyRow D ζ color 1).bondVar)
    (hshift : R.bondShift = S.bondShift) :
    rowTestValue D R G P =
      gaussianSelectedSpatialHeat (selectedIncidentBonds D color) (gaussianSpinTest D S G P) x /
      gaussianSelectedSpatialHeat (selectedIncidentBonds D color) (gaussianSpinTest D S G (fun _ => 1)) x ∧
      gaussianSelectedSpatialHeat (selectedIncidentBonds D color) (gaussianSpinTest D S G (fun _ => 1)) x =
        rootNormalizer R := by
  let m := (D.N-1)+2
  let p := selectedIncidentBonds D color
  let f := gaussianSelectedScale p x
  have hE (g : EuclideanSpace ℝ (Edge m)) :
      rowEnergy R (oldGaussianMap m g) = rowEnergy S (oldGaussianMap m (f g)) := by
    have e (j : Edge m) : Real.sqrt (R.bondVar j) * g j = Real.sqrt (S.bondVar j) * f g j := by
      rw [hRx, incident_bond_variance D ζ color hx j, ← hS1]
      simp only [f, selectedScale_coordinate]
      split
      · rw [Real.sqrt_mul (hS.2.2.1 j)]
        ring
      · simp
    funext y σ
    simp only [rowEnergy, hshift]
    exact congrArg (fun w => (∑ i, y i * Paper.spinSign (σ i)) + w)
      (Finset.sum_congr rfl fun j _ => by
        change (Real.sqrt (R.bondVar j) * g j + S.bondShift j) * _ * _ =
          (Real.sqrt (S.bondVar j) * f g j + S.bondShift j) * _ * _
        rw [e j])
  have oneR (g : Couplings m) : conditionalSpinTest D R G (fun _ => 1) g = 1 := by
    let _ := ((normalizedRowLawsV3.1 m R hR).2.2.2.1 G.depth G.level G.tree).2
      G.schedule.2.1 G.schedule.1 g 0
    simp [conditionalSpinTest, readSpins]
  have hN (Q : SourceTest D k) (g : EuclideanSpace ℝ (Edge m)) :
      gaussianSpinTest D R G Q g = gaussianSpinTest D S G Q (f g) := by
    obtain ⟨hU, hT⟩ := energyLaw_congr hμ hs hc (hE g)
    unfold gaussianSpinTest weightedSpinTest rootLogWeight conditionalSpinTest
    dsimp only [Function.comp_apply]
    rw [hs, congrFun (congrFun hU 0) 0, congrFun (hT G.level G.tree) 0]
  have hInt (Q : SourceTest D k) :
      (∫ g, gaussianSpinTest D R G Q g ∂stdGaussian _) = ∫ g, weightedSpinTest D R G Q g ∂couplingLaw m := by
    have hm : Measurable (weightedSpinTest D R G Q) :=
      ((Real.continuous_exp.comp (rootLogWeight_jets R hR).1.continuous).mul
        (conditionalSpinTest_smooth D R hR G Q).continuous).measurable
    have hh := integral_map ((WithLp.measurable_ofLp 2 (Couplings m)).aemeasurable
      (μ := stdGaussian (EuclideanSpace ℝ (Edge m)))) hm.aestronglyMeasurable
    rw [stdGaussian_map_ofLp] at hh
    exact hh.symm
  have hEq (Q : SourceTest D k) : gaussianSelectedSpatialHeat p (gaussianSpinTest D S G Q) x =
      ∫ g, weightedSpinTest D R G Q g ∂couplingLaw m := by
    unfold gaussianSelectedSpatialHeat
    simp_rw [show gaussianSelectedScale p x = f from rfl, ← hN Q]
    exact hInt Q
  have hRoot : gaussianSelectedSpatialHeat p (gaussianSpinTest D S G (fun _ => 1)) x = rootNormalizer R := by
    simpa only [weightedSpinTest, oneR, mul_one, rootLogWeight, rootNormalizer] using hEq (fun _ => 1)
  exact ⟨by rw [rowTestValue_eq_weighted D R hR, hRoot, hEq P], hRoot⟩

private def selectedHessian {I : Type} [Fintype I] [DecidableEq I] (p : I → Bool)
    (F : EuclideanSpace ℝ I → ℝ) (g : EuclideanSpace ℝ I) : ℝ :=
  ∑ i, if p i then diagonalHessian F g (EuclideanSpace.basisFun I ℝ i) else 0

private theorem selectedHessian_continuous {I : Type} [Fintype I] [DecidableEq I] (p : I → Bool)
    (F : EuclideanSpace ℝ I → ℝ) (hF : ContDiff ℝ ∞ F) : Continuous (selectedHessian p F) := by
  have hH : Continuous (fderiv ℝ (fderiv ℝ F)) :=
    (hF.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)
  unfold selectedHessian
  apply continuous_finsetSum _
  intro i _
  by_cases hi : p i = true
  · simpa only [hi, ite_true, diagonalHessian] using
      (hH.clm_apply continuous_const).clm_apply
        (continuous_const (y := EuclideanSpace.basisFun I ℝ i))
  · simpa only [ite_eq_right hi] using (continuous_const (y := (0 : ℝ)))

private theorem selectedHessian_bound {I : Type} [Fintype I] [DecidableEq I] (p : I → Bool)
    (F : EuclideanSpace ℝ I → ℝ) (g : EuclideanSpace ℝ I) (B : ℝ) (hB : 0 ≤ B)
    (h : ‖fderiv ℝ (fderiv ℝ F) g‖ ≤ B) : ‖selectedHessian p F g‖ ≤ (Fintype.card I : ℝ) * B := by
  unfold selectedHessian
  apply (norm_sum_le _ _).trans
  rw [← show (∑ _ : I, B) = (Fintype.card I : ℝ) * B by simp [nsmul_eq_mul]]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : p i = true
  · simp only [hi, ite_true, diagonalHessian]
    have hV := (EuclideanSpace.basisFun I ℝ).norm_eq_one i
    have hh := (fderiv ℝ (fderiv ℝ F) g).le_opNorm (EuclideanSpace.basisFun I ℝ i)
    rw [hV, mul_one] at hh
    exact (((fderiv ℝ (fderiv ℝ F) g) (EuclideanSpace.basisFun I ℝ i)).le_opNorm
      (EuclideanSpace.basisFun I ℝ i)).trans (by rw [hV, mul_one]; exact hh.trans h)
  · simpa only [ite_eq_right hi, norm_zero] using hB

private def selectedHeatSlope {I : Type} [Fintype I] [DecidableEq I] (p : I → Bool)
    (F : EuclideanSpace ℝ I → ℝ) (x : ℝ) : ℝ :=
  (1/2 : ℝ) * gaussianSelectedSpatialHeat p (selectedHessian p F) x

private theorem selectedHeat_derivative {I : Type} [Fintype I] [DecidableEq I] (p : I → Bool)
    (F : EuclideanSpace ℝ I → ℝ) (hF : ContDiff ℝ ∞ F) (B K : ℝ) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (h : ∀ r ≤ 2, ∀ g, ‖iteratedFDeriv ℝ r F g‖ ≤ B * Real.exp (K * ‖g‖)) :
    Continuous (gaussianSelectedSpatialHeat p F) ∧ Continuous (selectedHeatSlope p F) ∧
    ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (gaussianSelectedSpatialHeat p F)
      (selectedHeatSlope p F x) (Icc 0 1) x := by
  have h₀ g : ‖F g‖ ≤ B * Real.exp (K * ‖g‖) := by
    simpa only [norm_iteratedFDeriv_zero] using h 0 (by decide) g
  have h₁ g : ‖fderiv ℝ F g‖ ≤ B * Real.exp (K * ‖g‖) := by
    simpa only [norm_iteratedFDeriv_one] using h 1 (by decide) g
  have h₂ g : ‖fderiv ℝ (fderiv ℝ F) g‖ ≤ B * Real.exp (K * ‖g‖) := by
    rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    exact h 2 le_rfl g
  have hc := continuous_gaussianSelectedSpatialHeat p F hF.continuous B K hB hK h₀
  have ht := continuous_gaussianSelectedSpatialHeat p (selectedHessian p F)
    (selectedHessian_continuous p F hF) ((Fintype.card I : ℝ)*B) K (by positivity) hK (fun g => by
      rw [mul_assoc]
      exact selectedHessian_bound p F g _ (by positivity) (h₂ g))
  have hSlope : Continuous (selectedHeatSlope p F) := continuous_const.mul ht
  exact ⟨hc,hSlope, hasDerivWithinAt_Icc_of_continuous_derivative _ _ hc.continuousOn hSlope.continuousOn
    (fun x hx => hasDerivAt_gaussianSelectedSpatialHeat p F (hF.of_le (by simp))
      B K hB hK h₀ h₁ h₂ x hx.1)⟩

private theorem diagonalHessian_comp_linear {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Q : F → ℝ) (hQ : ContDiff ℝ ∞ Q)
    (L : E →L[ℝ] F) (g v : E) :
    diagonalHessian (Q ∘ L) g v = diagonalHessian Q (L g) (L v) := by
  rw [diagonalHessian_eq _ (hQ.comp L.contDiff), diagonalHessian_eq _ hQ,
    L.iteratedFDeriv_comp_right hQ g (by simp : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))]
  rfl

set_option maxHeartbeats 2000000 in
private theorem rounded_selectedHeat_value_and_slope (D : Trial) (R : CascadeRow ((D.N-1)+2))
    (hR : AdmissibleRow R) {fixed : Set Level} (M : RetainedMesh fixed) {k : ℕ}
    (G : OriginalTree k) (P : SourceTest D k) (p : Edge ((D.N-1)+2) → Bool) (x : ℝ)
    (hx : x ∈ Icc 0 1) :
    let W := fun j => gaussianSpinTest D (M.row R j) (M.tree G j) P
    let W₀ := gaussianSpinTest D R G P
    Tendsto (fun j => gaussianSelectedSpatialHeat p (W j) x) atTop
      (𝓝 (gaussianSelectedSpatialHeat p W₀ x)) ∧
    Tendsto (fun j => selectedHeatSlope p (W j) x) atTop (𝓝 (selectedHeatSlope p W₀ x)) := by
  intro W W₀
  let m := (D.N-1)+2
  let E := oldGaussianMap m
  let I := Edge m
  let s := gaussianSelectedScale p x
  choose K hK using fun i => (hR.2.2.2 i).2.2
  let B := spinJetConstant D R G P K
  let a := spinJetRate D R
  let A := (Fintype.card I : ℝ) * (1 + Real.sqrt 1)
  have h_a : 0 ≤ a := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hr (j : ℕ) := admissible_rounded R hR M j
  have hj (j : ℕ) : ContDiff ℝ ∞ (W j) ∧ 0 ≤ B ∧ ∀ r ≤ 2, ∀ g,
      ‖iteratedFDeriv ℝ r (W j) g‖ ≤ B * Real.exp (a * ‖g‖) :=
    gaussianSpinTest_jets D (M.row R j) (hr j) (M.tree G j) P K hK
  have hb : 0 ≤ B := (hj 0).2.1
  have hBounds (j : ℕ) (r : ℕ) (hr' : r ≤ 2) (z : EuclideanSpace ℝ I) :
      ‖iteratedFDeriv ℝ r (W j) (s z)‖ ≤ B * Real.exp ((a * A) * ‖z‖) := by
    apply ((hj j).2.2 r hr' (s z)).trans
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      ((mul_le_mul_of_nonneg_left (norm_gaussianSelectedScale_le p x 1 hx.2 z) h_a).trans_eq
        (by dsimp [A]; ring))) hb
  have hInt := integrable_exp_mul_norm_gaussian (stdGaussian (EuclideanSpace ℝ I)) (a*A)
  constructor
  · unfold gaussianSelectedSpatialHeat
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z : EuclideanSpace ℝ I => B * Real.exp ((a*A)*‖z‖))
    · exact .of_forall fun j => (((hj j).1.continuous).comp s.continuous).measurable.aestronglyMeasurable
    · exact .of_forall fun j => .of_forall fun z => by simpa only [norm_iteratedFDeriv_zero] using hBounds j 0 (by decide) z
    · exact hInt.const_mul _
    · exact .of_forall fun z => rounded_weightedSpinTest_limit D R hR M G P (E (s z))
  · apply Tendsto.const_mul
    unfold gaussianSelectedSpatialHeat
    apply tendsto_integral_filter_of_dominated_convergence
      (fun z : EuclideanSpace ℝ I => ((Fintype.card I : ℝ)*B) * Real.exp ((a*A)*‖z‖))
    · exact .of_forall fun j => ((selectedHessian_continuous p (W j) (hj j).1).comp s.continuous).measurable.aestronglyMeasurable
    · refine .of_forall fun j => .of_forall fun z => ?_
      rw [mul_assoc]
      apply selectedHessian_bound p _ _ _ (by positivity)
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
      exact hBounds j 2 le_rfl z
    · exact hInt.const_mul _
    · refine .of_forall fun z => tendsto_finsetSum _ (fun i _ => ?_)
      by_cases hi : p i = true
      · simp only [hi, ite_true]
        have hS (S : CascadeRow m) (hS : AdmissibleRow S) (U : OriginalTree k) :
            ContDiff ℝ ∞ (weightedSpinTest D S U P) :=
          (rootLogWeight_jets S hS).1.exp.mul (conditionalSpinTest_smooth D S hS U P)
        simp only [W,W₀,gaussianSpinTest]
        simp_rw [diagonalHessian_comp_linear _ (hS (M.row R _) (hr _) (M.tree G _)),
          diagonalHessian_comp_linear _ (hS R hR G)]
        exact rounded_weightedSpinTest_hessian D R hR M G P (E (s z))
          (E (EuclideanSpace.basisFun I ℝ i))
      · simpa only [ite_eq_right hi] using (tendsto_const_nhds (x := (0 : ℝ)))

private def normalizedHeatSlope {I : Type} [Fintype I] [DecidableEq I] (p : I → Bool)
    (F Z : EuclideanSpace ℝ I → ℝ) (x : ℝ) : ℝ :=
  (selectedHeatSlope p F x * gaussianSelectedSpatialHeat p Z x -
    gaussianSelectedSpatialHeat p F x * selectedHeatSlope p Z x) /
      (gaussianSelectedSpatialHeat p Z x)^2

private theorem incident_selected_derivative (D : Trial) (ζ : SourceParameters) (color : Fin 2)
    (R : ℝ → CascadeRow ((D.N-1)+2)) (hR : ∀ x, AdmissibleRow (R x))
    {k : ℕ} (G : OriginalTree k) (P : SourceTest D k)
    (hμ : ∀ x, (R x).μ = (R 1).μ) (hs : ∀ x, (R x).s = (R 1).s)
    (hc : ∀ x, (R x).clock = (R 1).clock)
    (hRx : ∀ x, (R x).bondVar = (incidentOnlyRow D ζ color x).bondVar)
    (hshift : ∀ x, (R x).bondShift = (R 1).bondShift) :
    let p := selectedIncidentBonds D color
    let F := gaussianSpinTest D (R 1) G P
    let Z := gaussianSpinTest D (R 1) G (fun _ => 1)
    let slope := normalizedHeatSlope p F Z
    ContinuousOn slope (Icc 0 1) ∧ (∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun y => rowTestValue D (R y) G P) (slope x) (Icc 0 1) x) := by
  intro p F Z slope
  choose K hK using fun i => ((hR 1).2.2.2 i).2.2
  have reg (Q : SourceTest D k) := gaussianSpinTest_jets D (R 1) (hR 1) G Q K hK
  have heat (Q : SourceTest D k) := selectedHeat_derivative p _ (reg Q).1
    (spinJetConstant D (R 1) G Q K) (spinJetRate D (R 1)) (reg Q).2.1
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (reg Q).2.2
  have eqn (x : ℝ) (hx : x ∈ Icc 0 1) := incident_value_eq_selected D ζ color G P hx
    (hR x) (hR 1) (hμ x) (hs x) (hc x) (hRx x) (hRx 1) (hshift x)
  have hNe (x : ℝ) (hx : x ∈ Icc 0 1) : gaussianSelectedSpatialHeat p Z x ≠ 0 := by
    have h := (normalizedRowLawsV3.1 _ (R x) (hR x)).2.2.2.2.2.2.1
    exact (eqn x hx).2 ▸ h.ne'
  have hF := heat P
  have hZ := heat (fun _ => 1)
  refine ⟨?_,fun x hx => ?_⟩
  · exact ((hF.2.1.continuousOn.mul hZ.1.continuousOn).sub
      (hF.1.continuousOn.mul hZ.2.1.continuousOn)).div
        (hZ.1.continuousOn.pow _) (fun x hx => pow_ne_zero _ (hNe x hx))
  · exact ((hF.2.2 x hx).div (hZ.2.2 x hx) (hNe x hx)).congr
      (fun y hy => (eqn y hy).1) (eqn x hx).1

set_option maxHeartbeats 2200000 in
public theorem incidentProfileSlope_toPhysicalV5
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D) :
    profileSlopeLimit (PartialVarianceDirection.incident.profile D ζ color X)
      (derivWithin (fun x => rowTestValue D (incidentOnlyRow D ζ color x) X.history.original X.test)
        (Icc 0 1)) := by
  let c := PartialVarianceDirection.incident
  let R := incidentOnlyRow D ζ color
  let G := X.history.original
  let M := sourceMesh G
  let p := selectedIncidentBonds D color
  let F (Q : SourceTest D X.arity) j := gaussianSpinTest D (M.row (R 1) j) (M.tree G j) Q
  let F₀ (Q : SourceTest D X.arity) := gaussianSpinTest D (R 1) G Q
  let S := Icc (0 : ℝ) 1
  have unique := uniqueDiffOn_Icc (by norm_num : (0:ℝ) < 1)
  have hr (x : ℝ) : AdmissibleRow (R x) := c.admissible D K tag domain ζ color x
  have h₀ := incident_selected_derivative D ζ color R hr G X.test
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hj (j : ℕ) := incident_selected_derivative D ζ color (fun x => M.row (R x) j)
    (fun x => admissible_rounded (R x) (hr x) M j) (M.tree G j) X.test
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have deriv (x : ℝ) (hx : x ∈ S) :
      derivWithin (fun y => rowTestValue D (R y) G X.test) S x =
        normalizedHeatSlope p (F₀ X.test) (F₀ (fun _ => 1)) x :=
    (h₀.2 x hx).derivWithin (unique x hx)
  refine ⟨?_, h₀.1.congr (fun x hx => deriv x hx)⟩
  intro x hx
  have drv (j : ℕ) : profileSlope (c.profile D ζ color X) j x =
      normalizedHeatSlope p (F X.test j) (F (fun _ => 1) j) x :=
    ((hj j).2 x hx).derivWithin (unique x hx)
  have num := rounded_selectedHeat_value_and_slope D (R 1) (hr 1) M G X.test p x hx
  have den := rounded_selectedHeat_value_and_slope D (R 1) (hr 1) M G (fun _ => 1) p x hx
  have hn := (incident_value_eq_selected D ζ color G X.test hx (hr x) (hr 1)
    rfl rfl rfl rfl rfl rfl).2
  have hNe : gaussianSelectedSpatialHeat p (F₀ (fun _ => 1)) x ≠ 0 := by
    intro hzero
    exact ((normalizedRowLawsV3.1 _ (R x) (hr x)).2.2.2.2.2.2.1).ne' (hn.symm.trans hzero)
  have lim : Tendsto (fun j => normalizedHeatSlope p (F X.test j) (F (fun _ => 1) j) x)
      atTop (𝓝 (normalizedHeatSlope p (F₀ X.test) (F₀ (fun _ => 1)) x)) :=
    ((num.2.mul den.1).sub (num.1.mul den.2)).div (den.1.pow 2) (pow_ne_zero _ hNe)
  rw [deriv x hx]
  exact lim.congr' (.of_forall fun j => (drv j).symm)

public theorem incidentRetained_iff_physicalSlopeV5 : IncidentNormalizedRetainedScoresV4 ↔
    ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D), 0 < X.arity →
    ∀ (A : AddressedSource D X.history), CanonicalAppendGeometry A →
    ∀ x ∈ Icc (0 : ℝ) 1,
      derivWithin (fun u => rowTestValue D (incidentOnlyRow D ζ color u)
        X.history.original X.test) (Icc 0 1) x =
        PartialVarianceDirection.incident.score D ζ color X A x := by
  constructor
  · intro h D K tag domain ζ color X hk A hA x hx
    exact tendsto_nhds_unique
      ((incidentProfileSlope_toPhysicalV5 D K tag domain ζ color X).1 x hx)
      ((h D K tag domain ζ color X hk A hA).1 x hx)
  · intro h D K tag domain ζ color X hk A hA
    have H := incidentProfileSlope_toPhysicalV5 D K tag domain ζ color X
    have e := h D K tag domain ζ color X hk A hA
    refine ⟨fun x hx => ?_, H.2.congr (fun x hx => (e x hx).symm)⟩
    rw [← e x hx]
    exact H.1 x hx

@[expose] public def IncidentPhysicalSlopeV5 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (ζ : SourceParameters) (color : Fin 2) (X : RawTreeTest D), 0 < X.arity →
    ∀ A : AddressedSource D X.history, CanonicalAppendGeometry A → ∀ x ∈ Icc (0:ℝ) 1,
      derivWithin (fun t => rowTestValue D (incidentOnlyRow D ζ color t) X.history.original X.test)
        (Icc 0 1) x = PartialVarianceDirection.incident.score D ζ color X A x

public theorem incidentRetainedScores_fromPhysicalV5 (slope : IncidentPhysicalSlopeV5) :
    IncidentNormalizedRetainedScoresV4 := incidentRetained_iff_physicalSlopeV5.mpr slope

end SKUpper.Marked.IncidentFinite
