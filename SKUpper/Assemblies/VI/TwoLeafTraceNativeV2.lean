module
public import SKUpper.Statements.VI.PositiveTerminalComparisonParts
import QuantitativeFollowup.FollowupCavityThirdRestMomentThermalEndpoint
import QuantitativeFollowup.FollowupCavityCubicComparison
import QuantitativeFollowup.FollowupCavityThreeNativeComparison
import QuantitativeFollowup.FollowupCavityCubicProfileContinuity
import QuantitativeFollowup.FollowupCavityTerminalObservable

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory FourPapersCommon QuantitativeFollowup QuantitativePaper
open FiniteTerminalGenealogy
open scoped Topology

namespace SKUpper

private theorem stable_cdf_floor (D : Trial) (q : Level) : D.s ≤ cdf D q :=
  parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property q

private theorem stable_mean_contact (D : Trial) (h : StableOrdinary D)
    (q : Level) (hq : q ∈ freeSupport D) : expectedSelfOverlap D q = (q : ℝ) :=
  (vector_free_support_contact D.positiveSize D.profile.val D.s
    ⟨D.floorRange.1.le, D.floorRange.2.trans_lt (by norm_num)⟩ D.profile.property
    D.β (oldTime D) D.s D.positiveBeta.ne' (by
      have hp := (stableTimeRange D h).1
      unfold oldTime
      linarith)
    D.floorRange.1.le (fun μ hμ => h.2.2.2.2 ⟨μ, hμ⟩) q hq).2

private theorem physical_pair_integral {n : ℕ} (hn : 0 < n)
    (μ : Paper.ParisiMeasure) (β ρ a : ℝ) (hβ : 0 < β) (hρ : ρ ∈ Ioc (0 : ℝ) 1)
    (q : Level) (F : Configuration (n+1) × Configuration (n+1) → ℝ) :
    (∫ σ, F σ ∂(anisotropicBinarySpinProbability
      (followupCavitySpinModel n β ρ hβ hρ 1 ⟨zero_le_one, le_rfl⟩) μ a q : Measure _)) =
      ∫ z, F z.2 ∂vectorConditionalReplicaLaw μ β (1-ρ) a (by linarith [hρ.1]) q := by
  let R := followupCavitySpinModel n β ρ hβ hρ 1 ⟨zero_le_one, le_rfl⟩
  let G : CavityThreeTerminalSpins (n+1) → ℝ := fun σ => F σ.1
  have hm : Measurable F := measurable_of_finite F
  rw [anisotropicBinarySpinProbability_eq_fresh_pair]
  have h₁ := integral_map (μ := anisotropicFreshTerminalPairLaw R μ a q)
    measurable_snd.aemeasurable hm.aestronglyMeasurable
  have h₂ := integral_map (μ := cavityThreeDescendantLaw R μ a q)
    (measurable_id.prodMap measurable_fst).aemeasurable
    (hm.comp measurable_snd).aestronglyMeasurable
  have h₃ := followup_cavity_one_three_descendant_integral hn μ β ρ a hβ hρ q G
  have h₄ := integral_map (μ := cavityVectorThreeDescendantLaw (n := n+1) μ β (1-ρ) a
    (by linarith [hρ.1]) q) (measurable_id.prodMap measurable_fst).aemeasurable
    (hm.comp measurable_snd).aestronglyMeasurable
  rw [cavityThreeDescendantLaw_pair_projection] at h₂
  rw [cavityVectorThreeDescendantLaw_pair_projection] at h₄
  exact h₁.trans (h₂.trans (h₃.trans h₄.symm))

private theorem physical_cubic_endpoint {n : ℕ} (hn : 0 < n)
    (μ : Paper.ParisiMeasure) (β ρ a : ℝ) (hβ : 0 < β) (hρ : ρ ∈ Ioc (0 : ℝ) 1) :
    let ht : 1 - ρ ≤ 1 := by linarith [hρ.1]
    let R := followupCavitySpinModel n β ρ hβ hρ 1 ⟨zero_le_one, le_rfl⟩
    let m := vectorMeanOverlap (n := n+1) μ β (1-ρ) a ht
    let H := fun q => ∫ z, |overlap (n+1) z.2.1 z.2.2 - m q|^3
      ∂vectorConditionalReplicaLaw μ β (1-ρ) a ht q
    Integrable H (parisiFreeMeasure μ a) ∧
    (∀ q : Level, m q = (q : ℝ) → cavityCubicPairMoment R μ a q ≤
      4 * H q + 32 * ((n+1 : ℕ) : ℝ)⁻¹^3) := by
  dsimp only
  let ht : 1 - ρ ≤ 1 := by linarith [hρ.1]
  let R := followupCavitySpinModel n β ρ hβ hρ 1 ⟨zero_le_one, le_rfl⟩
  let m := vectorMeanOverlap (n := n+1) μ β (1-ρ) a ht
  let K := anisotropicBinarySpinProbability R μ a
  let F := fun (z : Level × (Configuration (n+1) × Configuration (n+1))) =>
    |overlap (n+1) z.2.1 z.2.2 - m z.1|^3
  have hF : Continuous F := by
    have ho : Continuous (fun σ : Configuration (n+1) × Configuration (n+1) =>
        overlap (n+1) σ.1 σ.2) := continuous_of_discreteTopology
    exact ((ho.comp continuous_snd).sub
      ((continuous_vectorMeanOverlap μ β (1-ρ) a ht).comp continuous_fst)).abs.pow 3
  have hc := continuous_integral_probability_family F hF K
    (continuous_anisotropicBinarySpinProbability_split R μ a)
  constructor
  · have hi : Integrable (fun q : Level => ∫ σ, F (q, σ) ∂(K q : Measure _))
        (parisiFreeMeasure μ a) := by
      simpa only [IntegrableOn, Measure.restrict_univ] using
        hc.continuousOn.integrableOn_compact (μ := parisiFreeMeasure μ a) isCompact_univ
    convert hi using 1
    funext q
    exact (physical_pair_integral hn μ β ρ a hβ hρ q (fun σ => F (q, σ))).symm
  · intro q hq
    change m q = (q : ℝ) at hq
    rw [← physical_pair_integral hn μ β ρ a hβ hρ q
      (fun σ => |overlap (n+1) σ.1 σ.2 - m q|^3)]
    change (∫ σ : Configuration (n+1) × Configuration (n+1),
      |cavityRestOverlap n σ.1 σ.2 - (q : ℝ)|^3 ∂(K q : Measure _)) ≤ _
    rw [hq]
    let f : Configuration (n+1) × Configuration (n+1) → ℝ :=
      fun σ => |overlap (n+1) σ.1 σ.2 - (q : ℝ)|^3
    let g : Configuration (n+1) × Configuration (n+1) → ℝ :=
      fun σ => |cavityRestOverlap n σ.1 σ.2 - (q : ℝ)|^3
    let c := 32 * ((n+1 : ℕ) : ℝ)⁻¹^3
    have hf : Integrable f (K q : Measure _) := Integrable.of_finite
    have hg : Integrable g (K q : Measure _) := Integrable.of_finite
    have hb (σ : Configuration (n+1) × Configuration (n+1)) : g σ ≤ 4 * f σ + c := by
      dsimp only [g, f, c]
      have h := norm_add_cube_le
        (overlap (n+1) σ.1 σ.2 - (q : ℝ))
        (cavityRestOverlap n σ.1 σ.2 - overlap (n+1) σ.1 σ.2)
      rw [sub_add_sub_cancel' _ _ _] at h
      simp only [Real.norm_eq_abs] at h
      have hs := pow_le_pow_left₀ (abs_nonneg _) (cavityRestOverlap_full_difference_le hn σ.1 σ.2) 3
      exact h.trans (by
        rw [show (2 / ((n+1 : ℕ) : ℝ))^3 = 8 * ((n+1 : ℕ) : ℝ)⁻¹^3 by
          rw [div_pow, inv_pow, div_eq_mul_inv]
          norm_num] at hs
        linarith)
    have hi := integral_mono hg ((hf.const_mul 4).add (integrable_const c)) hb
    simp only [Pi.add_apply] at hi
    rwa [integral_add (hf.const_mul 4) (integrable_const c), integral_const_mul, integral_const,
      probReal_univ, one_smul] at hi

private theorem stable_physical_endpoint (D : Trial) (h : StableOrdinary D) :
    Integrable (stablePhysicalCubic D) (freeMeasure D) ∧
    (∀ q ∈ freeSupport D, cavityCubicPairMoment (stableCavityRow D (stableTimeRange D h) 1)
      D.profile.val D.s q ≤ 4 * stablePhysicalCubic D q + 32 * (D.N : ℝ)⁻¹^3) := by
  have hc (q : Level) (hq : q ∈ freeSupport D) := stable_mean_contact D h q hq
  cases D with
  | mk N β ρ s hN hβ hρ hs μ =>
    cases N with
    | zero => exact (Nat.lt_irrefl 0 hN).elim
    | succ n =>
      have hn : 0 < n := by have hh := h.2.1; change 2 ≤ n + 1 at hh; omega
      have he := physical_cubic_endpoint hn μ.val β ρ s hβ (stableTimeRange _ h)
      exact ⟨he.1, fun q hq => he.2 q (hc q hq)⟩

private theorem stable_row_transfer (D : Trial) (h : StableOrdinary D) (w : Level) :
    (∫ q, cavityCubicPairMoment (stableCavityRow D (stableTimeRange D h) w)
      D.profile.val D.s q ∂freeMeasure D) ≤
      4 * Real.exp (21 * D.β^2) * (∫ q, stablePhysicalCubic D q ∂freeMeasure D) +
      32 * Real.exp (21 * D.β^2) * (D.N : ℝ)⁻¹^3 := by
  let ht := stableTimeRange D h
  let P := fun w => cavityCubicPairMoment (stableCavityRow D ht w) D.profile.val D.s
  let c := 32 * (D.N : ℝ)⁻¹^3
  let E := Real.exp (21 * D.β^2)
  let : IsFiniteMeasure (freeMeasure D) := by unfold freeMeasure; infer_instance
  have hN := h.2.1
  have hn : 0 < stableRestSize D := by dsimp only [stableRestSize]; omega
  have hcomp : (∫ q, P w q ∂freeMeasure D) ≤ E * (∫ q, P 1 q ∂freeMeasure D) :=
    cavityThirdMoment_comparison hn D.β D.ρ D.positiveBeta ht D.profile.val D.s
      (stableFloorRange D) (stable_cdf_floor D 0) w 1 w.property (by norm_num)
  have hphys := stable_physical_endpoint D h
  have hle := integral_mono_ae
    (integrable_cavityCubicPairMoment (stableCavityRow D ht 1) D.profile.val D.s)
    ((hphys.1.const_mul 4).add (integrable_const c)) (by
      filter_upwards [(freeMeasure D).support_mem_ae] with q hq
      exact hphys.2 q hq)
  simp only [Pi.add_apply] at hle
  change (∫ q, P 1 q ∂freeMeasure D) ≤
    ∫ q : Level, 4 * stablePhysicalCubic D q + c ∂freeMeasure D at hle
  rw [integral_add (hphys.1.const_mul 4) (integrable_const c), integral_const_mul,
    integral_const, smul_eq_mul] at hle
  have hm : (freeMeasure D).real univ = 1 - D.s := by
    rw [freeMeasure, Measure.real, parisiFreeMeasure_univ,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (stableFloorRange D).2)]
  rw [hm] at hle
  have hE : 0 ≤ E := Real.exp_nonneg _
  have hcs : (1 - D.s) * c ≤ c := by
    exact mul_le_of_le_one_left (by dsimp only [c]; positivity) (by linarith [D.floorRange.1])
  calc
    _ ≤ E * (∫ q, P 1 q ∂freeMeasure D) := hcomp
    _ ≤ E * (4 * (∫ q, stablePhysicalCubic D q ∂freeMeasure D) + c) :=
      mul_le_mul_of_nonneg_left (hle.trans (add_le_add le_rfl hcs)) hE
    _ = _ := by dsimp only [c, E]; ring

private theorem continuous_grid_cavity_cubic {n : ℕ} (β ρ a : ℝ)
    (hβ : 0 < β) (hρ : ρ ∈ Ioc (0 : ℝ) 1) (μ : Paper.ParisiMeasure)
    (hfloor : a ≤ Paper.parisiCDF μ 0) (q : Level) (j : ℕ) :
    Continuous (fun w : Level => cavityCubicPairMoment
      (followupCavitySpinModel n β ρ hβ hρ w w.property) (Paper.parisiGridMeasure μ j) a q) := by
  let s := Paper.parisiGridRSBScheme μ j
  let Q := anisotropicBinaryObservationSchedule q
  let T := anisotropicBinaryObservationTree
  have hs : s.q 1 = 0 := Paper.parisiGridSchemeOverlap_one j
  have hm : Paper.parisiSchemeMeasure s = Paper.parisiGridMeasure μ j :=
    FRSB.parisiSchemeMeasure_grid_eq μ j
  have hf : a ≤ Paper.parisiCDF (Paper.parisiSchemeMeasure s) 0 := by
    rw [hm, ← zeroMass_eq_parisiCDF_zero, parisiGridMeasure_root_mass, zeroMass_eq_parisiCDF_zero]
    exact hfloor
  obtain ⟨k, r, e, hr, hrzero, _, he, hezero, hetop, hlevels⟩ :=
    exists_same_measure_floor_observation_scheme_embedding s hs a hf Q
      (anisotropicBinaryObservationSchedule_antitone q) 2 (by norm_num) rfl rfl
  let d := observationEmbeddingGaps e
  have hdepth : observationRefinementDepth d 2 = k+2 :=
    (observationRefinementDepth_embedding e he hezero 2).trans hetop
  have hl (i : ℕ) : anisotropicRecordedSchemeSchedule r (observationRefinementDepth d i) = Q i := by
    rw [observationRefinementDepth_embedding e he hezero]
    exact hlevels i
  let U := observationTreeDepthCast hdepth (observationRefineTree d T)
  let F : Configuration (n+1) × Configuration (n+1) → ℝ :=
    fun σ => |cavityRestOverlap n σ.1 σ.2 - (q : ℝ)|^3
  let G : TerminalSpins (Configuration (n+1)) U → ℝ :=
    fun σ => F (observationRefinementTerminalProject d T hdepth σ)
  have heq (w : Level) :
      cavityCubicPairMoment (followupCavitySpinModel n β ρ hβ hρ w w.property)
        (Paper.parisiGridMeasure μ j) a q =
      followupCavityPhysicalExpectation n β ρ hβ hρ r a U (cavityTerminalSampleObservable U G) w := by
    let R := followupCavitySpinModel n β ρ hβ hρ w w.property
    have hmap := anisotropicRecordedProfileTreeLaw_refined_scheme R r a Q d hl T hdepth
    rw [hr, hm] at hmap
    change _ = (anisotropicRecordedEnergyProbability R (Paper.parisiGridMeasure μ j) a Q T :
      Measure (CavityPathRecordSpace T (n+1))) at hmap
    rw [followupCavityPhysicalExpectation_terminal_integral β ρ hβ hρ r a hrzero U G w w.property]
    change (∫ σ, F σ ∂(anisotropicBinarySpinProbability R (Paper.parisiGridMeasure μ j) a q :
      Measure _)) = _
    rw [← cavityBinaryObservation_energy_integral R (Paper.parisiGridMeasure μ j) a q F, ← hmap]
    have htest : Measurable (fun z : CavityPathRecordSpace T (n+1) =>
        F (finiteCascadeRecordTerminalSpins T z.2)) :=
      (measurable_of_finite F).comp
        ((measurable_finiteCascadeRecordTerminalSpins T).comp measurable_snd)
    rw [integral_map (measurable_id.prodMap
      (measurable_observationRefinementDepthProject d T hdepth)).aemeasurable
      htest.aestronglyMeasurable]
    apply integral_congr_ae
    exact .of_forall fun z => (congrArg F (observationRefinementTerminalProject_record d T hdepth z.2)).symm
  have hc := (contDiffOn_followupCavityPhysicalExpectation n β ρ hβ hρ r a U
    (cavityTerminalSampleObservable U G)).continuousOn
  exact (hc.comp_continuous continuous_subtype_val Subtype.property).congr (fun w => (heq w).symm)

private theorem measurable_of_profile_grid {X : Type} [MeasurableSpace X]
    (F : Paper.ParisiMeasure → X → ℝ) (μ : Paper.ParisiMeasure)
    (hF : ∀ x, Continuous (fun ν => F ν x))
    (hGrid : ∀ j, Measurable (F (Paper.parisiGridMeasure μ j))) : Measurable (F μ) :=
  measurable_of_tendsto_metrizable hGrid <| tendsto_pi_nhds.mpr fun x =>
    ((hF x).tendsto μ).comp (FRSB.tendsto_parisiGridMeasure μ)

private theorem continuous_cubic_profile_at_level {n : ℕ} (R : AnisotropicSpinModel (n+1))
    (a : ℝ) (q : Level) :
    Continuous (fun μ : Paper.ParisiMeasure => cavityCubicPairMoment R μ a q) := by
  let f : Paper.ParisiMeasure × Level → ℝ := fun p => cavityCubicPairMoment R p.1 a p.2
  let g : Paper.ParisiMeasure → Paper.ParisiMeasure × Level := fun μ => (μ, q)
  have hf : Continuous f := continuous_cavityCubicPairMoment_profile R a
  have hg : Continuous g := continuous_id.prodMk continuous_const
  change Continuous (f ∘ g)
  exact hf.comp hg

private theorem measurable_cavity_cubic_family {n : ℕ} (R : Level → AnisotropicSpinModel (n+1))
    (μ : Paper.ParisiMeasure) (a : ℝ)
    (hGrid : ∀ (q : Level) (j : ℕ), Measurable
      (fun w => cavityCubicPairMoment (R w) (Paper.parisiGridMeasure μ j) a q)) :
    Measurable (fun wq : Level × Level => cavityCubicPairMoment (R wq.1) μ a wq.2) := by
  let P := fun (q w : Level) => cavityCubicPairMoment (R w) μ a q
  have hrow (q : Level) : Measurable (P q) :=
    measurable_of_profile_grid (fun ν w => cavityCubicPairMoment (R w) ν a q) μ
      (fun w => continuous_cubic_profile_at_level (R w) a q) (hGrid q)
  have hm : Measurable (Function.uncurry P) :=
    measurable_uncurry_of_continuous_of_measurable (u := P)
      (fun w => continuous_cavityCubicPairMoment (R w) μ a) hrow
  change Measurable (Function.uncurry P ∘ Prod.swap)
  exact hm.comp measurable_swap

private theorem measurable_stable_pair (D : Trial) (h : StableOrdinary D) :
    Measurable (fun wq : Level × Level => cavityCubicPairMoment
      (stableCavityRow D (stableTimeRange D h) wq.1) D.profile.val D.s wq.2) :=
  measurable_cavity_cubic_family (stableCavityRow D (stableTimeRange D h)) D.profile.val D.s
    (fun q j => (continuous_grid_cavity_cubic D.β D.ρ D.s D.positiveBeta (stableTimeRange D h)
      D.profile.val (stable_cdf_floor D 0) q j).measurable)

public theorem positiveTerminalComparisonTwoLeafTraceTransfer_local
    (D : Trial) (h : StableOrdinary D) :
    let ht := stableTimeRange D h
    let P := fun w => cavityCubicPairMoment (stableCavityRow D ht w) D.profile.val D.s
    Measurable (fun wq : Level × Level => P wq.1 wq.2) ∧
    (∀ w : Level, Integrable (P w) (freeMeasure D)) ∧
    Integrable (stablePhysicalCubic D) (freeMeasure D) ∧
    (∀ q : Level, D.s ≤ cdf D q) ∧
    (∀ w : Level, (∫ q, P w q ∂freeMeasure D) ≤
      4 * Real.exp (21 * D.β^2) * (∫ q, stablePhysicalCubic D q ∂freeMeasure D) +
        32 * Real.exp (21 * D.β^2) * (D.N : ℝ)⁻¹^3) ∧
    stableCubic D ht = sSup (range (fun w : Level => ∫ q, P w q ∂freeMeasure D)) ∧
    stableCubic D ht ∈ Icc (0 : ℝ) 8 := by
  dsimp only
  refine ⟨measurable_stable_pair D h, ?_, (stable_physical_endpoint D h).1,
    stable_cdf_floor D, stable_row_transfer D h, ?_, ?_⟩
  · intro w
    exact integrable_cavityCubicPairMoment (stableCavityRow D (stableTimeRange D h) w)
      D.profile.val D.s
  · unfold stableCubic cavityPhysicalCubicSupremum
    congr 1
  · exact cavityPhysicalCubicSupremum_bounds D.profile.val D.β D.ρ D.s
      D.positiveBeta (stableTimeRange D h) (stableFloorRange D)

public theorem positiveTerminalComparisonTwoLeafTraceTransfer_of_physicalCubicBound
    (hPhysical : ∀ β : ℝ, 1 < β → ∃ A : ℝ, 0 < A ∧ ∃ N₀ : ℕ,
      ∀ D : Trial, N₀ ≤ D.N → D.β = β → StableOrdinary D →
        (∫ q, stablePhysicalCubic D q ∂freeMeasure D) ≤
          A * logSize D.N ^ A * (1 + rootWidthTerm β D.profile.val / D.s) /
            clockMass D.N β D.ρ) :
    PositiveTerminalComparisonTwoLeafTraceTransferStatement := by
  refine ⟨positiveTerminalComparisonTwoLeafTraceTransfer_local, ?_⟩
  intro β hβ
  obtain ⟨A, hA, N₀, hEstimate⟩ := hPhysical β hβ
  let E := Real.exp (21 * β^2)
  let C := max A (max (4 * E * A) (32 * E))
  have hAC : A ≤ C := le_max_left _ _
  have hLead : 4 * E * A ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hError : 32 * E ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨C, hA.trans_le hAC, N₀, ?_⟩
  intro D hN hβD h
  let ht := stableTimeRange D h
  let L := logSize D.N
  let W := 1 + rootWidthTerm β D.profile.val / D.s
  let M := clockMass D.N β D.ρ
  have hLog : 1 ≤ L := by
    have hN0 : 0 ≤ (D.N : ℝ) := Nat.cast_nonneg _
    have hlog := Real.log_nonneg (show (1 : ℝ) ≤ 2 + D.N by linarith)
    unfold L logSize
    linarith
  have hX : 0 ≤ scalarExcess β D.profile.val := by
    unfold scalarExcess
    rw [← FRSB.parisiMinimizer_value]
    exact sub_nonneg.mpr (FRSB.parisiMinimizer_minimal β 0 D.profile.val)
  have hWidth : 0 ≤ W := by
    have hRoot : 0 ≤ rootWidthTerm β D.profile.val :=
      le_min zero_le_one (Real.rpow_nonneg hX _)
    exact add_nonneg zero_le_one (div_nonneg hRoot D.floorRange.1.le)
  have hMass : 0 ≤ M := by
    unfold M clockMass fieldSpeed
    exact mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (sq_nonneg _) ht.1.le)
  have hSup : stableCubic D ht ≤ 4 * E * (∫ q, stablePhysicalCubic D q ∂freeMeasure D) +
      32 * E * (D.N : ℝ)⁻¹^3 := by
    unfold stableCubic cavityPhysicalCubicSupremum
    apply csSup_le (range_nonempty _)
    rintro _ ⟨w, rfl⟩
    have hw := stable_row_transfer D h w
    rwa [hβD] at hw
  have hP : (∫ q, stablePhysicalCubic D q ∂freeMeasure D) ≤ A * L^A * W / M :=
    hEstimate D hN hβD h
  have hE : 0 ≤ 4 * E := by dsimp only [E]; positivity
  have hL : 0 ≤ L^A := Real.rpow_nonneg (zero_le_one.trans hLog) _
  have hpow : L^A ≤ L^C := Real.rpow_le_rpow_of_exponent_le hLog hAC
  calc
    _ ≤ 4 * E * (∫ q, stablePhysicalCubic D q ∂freeMeasure D) +
        32 * E * (D.N : ℝ)⁻¹^3 := hSup
    _ ≤ 4 * E * (A * L^A * W / M) + 32 * E * (D.N : ℝ)⁻¹^3 :=
      add_le_add (mul_le_mul_of_nonneg_left hP hE) le_rfl
    _ = (4 * E * A) * L^A * W / M + 32 * E * (D.N : ℝ)⁻¹^3 := by ring
    _ ≤ C * L^C * W / M + C * (D.N : ℝ)⁻¹^3 :=
      add_le_add (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul hLead hpow hL (hA.trans_le hAC).le) hWidth) hMass)
        (mul_le_mul_of_nonneg_right hError (by positivity))

end SKUpper
