module

public import SKUpper.Statements.VI.PositiveTerminalComparisonParts
import QuantitativeFollowup.FollowupCavityThreeNativeComparison
import QuantitativeFollowup.FollowupCavityNativeTerminalApproximation
import QuantitativePaper.VectorScoreEnergyLimit

@[expose] public section
noncomputable section

open Set Filter MeasureTheory ProbabilityTheory FourPapersCommon QuantitativeFollowup QuantitativePaper
open FiniteTerminalGenealogy
open scoped Topology BoundedContinuousFunction

namespace SKUpper

set_option maxHeartbeats 4000000 in
set_option backward.isDefEq.respectTransparency false in

theorem measurable_stableThreeLeafSquareV2 (D : Trial) (h : StableOrdinary D) :
    Measurable (fun wq : Level × Level => stableThreeLeafSquare D (stableTimeRange D h) wq.1 wq.2) := by
  classical
  let ht := stableTimeRange D h
  let n := stableRestSize D
  let T := cavityThreeObservationTree
  let F : CavityThreeTerminalSpins (n+1) → ℝ := fun σ =>
    (cavitySpinDifferencePairing (Finset.univ.erase (Fin.last n)) σ / (n : ℝ))^2 / 2
  let C : ℝ := ∑ σ : CavityThreeTerminalSpins (n+1), ‖F σ‖
  have hB (σ : CavityThreeTerminalSpins (n+1)) : ‖F σ‖ ≤ C :=
    Finset.single_le_sum (fun z _ => norm_nonneg (F z)) (Finset.mem_univ σ)
  let G : CavityPathRecordSpace T (n+1) →ᵇ ℝ :=
    BoundedContinuousFunction.mkOfBound
      ⟨fun z => F (finiteCascadeRecordTerminalSpins T z.2),
        (continuous_of_discreteTopology (f := F)).comp
          ((continuous_finiteCascadeRecordTerminalSpins T).comp continuous_snd)⟩
      (2*C) (fun z w => (dist_le_norm_add_norm _ _).trans
        ((add_le_add (hB _) (hB _)).trans_eq (by ring)))
  let R := stableCavityRow D ht
  let A (μ : Paper.ParisiMeasure) (w q : Level) : ℝ :=
    ∫ z, G z ∂(anisotropicRecordedEnergyProbability (R w) μ D.s
      (anisotropicBinaryObservationSchedule q) T : Measure (CavityPathRecordSpace T (n+1)))
  have hEq (w q : Level) : stableThreeLeafSquare D ht w q = A D.profile.val w q := by
    unfold stableThreeLeafSquare
    rw [← integral_div]
    exact (cavityThreeObservation_energy_integral (R w) D.profile.val D.s q F).symm
  have hJoint (w : Level) :
      Continuous (fun z : Paper.ParisiMeasure × Level => A z.1 w z.2) := by
    apply continuous_iff_continuousAt.mpr
    intro z
    let schedule := fun (u : Paper.ParisiMeasure × Level) => anisotropicBinaryObservationSchedule u.2
    have hq (i : ℕ) (_hi : i ≤ 2) :
        Tendsto (fun u => schedule u i) (𝓝 z) (𝓝 (schedule z i)) := by
      rcases i with _ | i
      · exact tendsto_const_nhds
      rcases i with _ | _
      · exact continuous_snd.continuousAt
      · exact tendsto_const_nhds
    have hmono (u : Paper.ParisiMeasure × Level) (i : ℕ) (_hi : i < 2) :
        schedule u (i+1) ≤ schedule u i :=
      anisotropicBinaryObservationSchedule_antitone u.2 (Nat.le_succ i)
    have hProb := tendsto_anisotropicRecordedProfileProbability_moving_schedule (R w)
      continuous_fst.continuousAt D.s schedule (schedule z) T hq hmono (hmono z)
    have hEnergy : Tendsto
        (fun u : Paper.ParisiMeasure × Level =>
          anisotropicRecordedEnergyProbability (R w) u.1 D.s (schedule u) T)
        (𝓝 z) (𝓝 (anisotropicRecordedEnergyProbability (R w) z.1 D.s (schedule z) T)) :=
      ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hProb
        ((continuous_anisotropicObservationEnergy (R w)).prodMap
          (continuous_observationTreeMap _ (continuous_anisotropicObservationEnergy (R w)) T))
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hEnergy G
  have hRowGrid (q : Level) (j : ℕ) :
      Measurable (fun w : Level => A (Paper.parisiGridMeasure D.profile.val j) w q) := by
    have hfloor : D.s ≤ Paper.parisiCDF D.profile.val 0 :=
      parisiCDF_floor_at_overlap D.profile.val D.s D.profile.property 0
    let Q := anisotropicBinaryObservationSchedule q
    have hc := (contDiffOn_followupCavityNativeTerminalExpectation_grid
      (n := n) D.β D.ρ D.positiveBeta ht D.profile.val D.s hfloor Q
      (anisotropicBinaryObservationSchedule_antitone q) (by norm_num : 0 < (2 : ℕ))
      rfl rfl T F j).continuousOn
    have hcc := hc.comp_continuous continuous_subtype_val (fun w : Level => w.property)
    have he (w : Level) :
        followupCavityNativeTerminalExpectation n D.β D.ρ D.positiveBeta ht
          (Paper.parisiGridMeasure D.profile.val j) D.s Q T F w =
        A (Paper.parisiGridMeasure D.profile.val j) w q := by
      exact followupCavityNativeTerminalExpectation_eq D.β D.ρ D.positiveBeta ht
        (Paper.parisiGridMeasure D.profile.val j) D.s Q T F w w.property
    simpa only [Function.comp_def, he] using hcc.measurable
  have hRow (q : Level) : Measurable (fun w : Level => A D.profile.val w q) := by
    refine measurable_of_tendsto_metrizable (hRowGrid q) (tendsto_pi_nhds.mpr fun w => ?_)
    let g : Paper.ParisiMeasure → Paper.ParisiMeasure × Level := fun μ => (μ, q)
    have hg : Continuous g := continuous_id.prodMk continuous_const
    have hp : Continuous (fun μ : Paper.ParisiMeasure => A μ w q) := by
      simpa only [g, Function.comp_def] using (hJoint w).comp hg
    simpa only [Function.comp_def] using
      (hp.tendsto D.profile.val).comp (FRSB.tendsto_parisiGridMeasure D.profile.val)
  let P := fun q w : Level => A D.profile.val w q
  have hSplit (w : Level) : Continuous (fun q => P q w) := by
    let g : Level → Paper.ParisiMeasure × Level := fun q => (D.profile.val, q)
    have hg : Continuous g := continuous_const.prodMk continuous_id
    simpa only [g, P, Function.comp_def] using (hJoint w).comp hg
  have hP : Measurable (Function.uncurry P) :=
    measurable_uncurry_of_continuous_of_measurable (u := P) hSplit hRow
  have he : (fun z : Level × Level => stableThreeLeafSquare D ht z.1 z.2) =
      Function.uncurry P ∘ (Prod.swap : Level × Level → Level × Level) := by
    funext z
    exact hEq z.1 z.2
  rw [he]
  exact hP.comp measurable_swap

end SKUpper
