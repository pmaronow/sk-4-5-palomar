module
public import SKUpper.MarkedAdapters.RetainedIndependentPairV4
import all SKUpper.W.K_III_1_9_12556cecc4cc.Main

@[expose] public section
noncomputable section
open Filter MeasureTheory Set QuantitativePaper
open scoped Topology
namespace SKUpper.Marked

private theorem continuousOn_of_bounded_profile_limits (F : ℕ → ℝ → ℝ) (f : ℝ → ℝ)
    (reg : ∀ j, DifferentiableOn ℝ (F j) (Icc 0 1))
    (B : ℝ) (bound : ∀ j x, x ∈ Icc (0:ℝ) 1 → ‖profileSlope F j x‖ ≤ B)
    (lim : ∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun j => F j x) atTop (𝓝 (f x))) :
    ContinuousOn f (Icc 0 1) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (bound 0 0 ⟨le_rfl,zero_le_one⟩)
  apply LipschitzOnWith.continuousOn (K := ⟨B,hB⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm,dist_eq_norm]
  exact le_of_tendsto' (((lim x hx).sub (lim y hy)).norm) fun j =>
    Convex.norm_image_sub_le_of_norm_derivWithin_le (reg j) (bound j) (convex_Icc _ _) hy hx

theorem sourceRootMoment_continuousOnV4 (reg : FiniteProfileRegularityV3) (bound : FiniteProfileScoreBoundV3)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) :
    ContinuousOn (fun x => rootNormalizer (twoProbeRow D (sourceAxis ζ color x)) *
      originalTestValue D (sourceAxis ζ color x) H.original P) (Icc 0 1) := by
  obtain ⟨B,hB⟩ := bound D K tag domain k H hk ζ color P
  exact continuousOn_of_bounded_profile_limits (profileMoment D H ζ color P) _
    (fun j => (reg D K tag domain k H hk ζ color P j).1) B hB
    (fun x _ => rounded_numerator_value D H.original P _ ((physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 _)
      (sourceMesh H.original))

theorem sourceRoot_continuousOnV4 (reg : FiniteProfileRegularityV3) (bound : FiniteProfileScoreBoundV3)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (ζ : SourceParameters) (color : Fin 2) :
    ContinuousOn (fun x => rootNormalizer (twoProbeRow D (sourceAxis ζ color x))) (Icc 0 1) := by
  obtain ⟨B,hB⟩ := bound D K tag domain k H hk ζ color (fun _ => 1)
  apply continuousOn_of_bounded_profile_limits (profileMoment D H ζ color (fun _ => 1)) _
    (fun j => (reg D K tag domain k H hk ζ color (fun _ => 1) j).1) B hB
  intro x hx
  let R := twoProbeRow D (sourceAxis ζ color x)
  have hr := (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 (sourceAxis ζ color x)
  let M := sourceMesh H.original
  change Tendsto (fun j => rootNormalizer (M.row R j) * rowTestValue D (M.row R j) (M.tree H.original j)
    (fun _ => 1)) atTop (𝓝 (rootNormalizer R))
  simp only [rounded_spin_one D H.original R hr M,mul_one]
  exact rounded_root_value R hr M

theorem sourceSpinMoment_continuousOnV4 (reg : FiniteProfileRegularityV3) (bound : FiniteProfileScoreBoundV3)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k) :
    ContinuousOn (fun x => originalTestValue D (sourceAxis ζ color x) H.original P) (Icc 0 1) := by
  have z := sourceRoot_continuousOnV4 reg bound D K tag domain H hk ζ color
  have q := sourceRootMoment_continuousOnV4 reg bound D K tag domain H hk ζ color P
  have hp (x : ℝ) := (rawNormalizationV4 D K tag domain.2.1 domain.2.2 (sourceAxis ζ color x)).1.ne'
  exact (q.div z (fun x _ => hp x)).congr (fun x _ => (mul_div_cancel_left₀ _ (hp x)).symm)

theorem rootPhysicalSlope_continuousOnV4 (reg : FiniteProfileRegularityV3) (bound : FiniteProfileScoreBoundV3)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    (choices : SourceChoices D) (realized : RealizedSourceChoices D choices) {k : ℕ}
    (H : HistoryTree k) (hk : 0 < k) (ζ : SourceParameters) (color : Fin 2) :
    ContinuousOn (fun x => rootPhysicalSlope D (choices k H) color (sourceAxis ζ color x)) (Icc 0 1) := by
  let A := choices k H
  let V := fun x w => graftValue D (sourceAxis ζ color x) color (pairGraft (A.independent w).original) (fun _ => 1)
  have hc (w : ℝ) : ContinuousOn (fun x => V x w) (Icc 0 1) := by
    dsimp only [V]
    simp only [RootCovariance.pairGraft_eq_terminalTest]
    exact sourceSpinMoment_continuousOnV4 reg bound D K tag domain (A.independent w) (by decide) ζ color _
  let _ := freeRanks_finite D
  have integ : ContinuousOn (fun x => ∫ w, V x w ∂freeRanks D.s) (Icc 0 1) := by
    intro x hx
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (2 : ℝ))
    · exact Eventually.of_forall fun t => (RootCovariance.independent_pair_integrable rawNormalizationV4
        domain realized (H := H) hk (sourceAxis ζ color t) color).aestronglyMeasurable
    · exact Eventually.of_forall fun t => ae_of_all _ fun w => by
        rw [Real.norm_eq_abs]
        exact RootCovariance.abs_independent_pair_le rawNormalizationV4 domain (sourceAxis ζ color t)
          color (A.independent w).original
    · exact integrable_const _
    · exact ae_of_all _ fun w => hc w x hx
  exact (sourceRoot_continuousOnV4 reg bound D K tag domain H hk ζ color).neg.mul
    (continuousOn_const.mul (continuousOn_const.mul integ))

def RootFinitePairRemainderV4 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2),
    ∀ x ∈ Icc (0:ℝ) 1,
      let R := twoProbeRow D (sourceAxis ζ color x)
      let M := sourceMesh H.original
      Tendsto (fun j => profileSlope (profileMoment D H ζ color (fun _ => 1)) j x -
        (-rootNormalizer (M.row R j) * (incidentVariance D / 2 *
          (D.s * retainedIndependentPairV4 D R M color j)))) atTop (𝓝 0)

theorem rootRetainedPairScore_of_finiteRemainderV4 (reg : FiniteProfileRegularityV3)
    (bound : FiniteProfileScoreBoundV3) (finite : RootFinitePairRemainderV4) : RootRetainedPairScoreV3 := by
  intro D K tag domain choices realized k H hk ζ color
  refine ⟨?_,rootPhysicalSlope_continuousOnV4 reg bound D K tag domain choices realized H hk ζ color⟩
  intro x hx
  let M := sourceMesh H.original
  let ξ := sourceAxis ζ color x
  let R := twoProbeRow D ξ
  have hr := (physicalTrialRowsV4 D K tag domain.2.1 domain.2.2).1 ξ
  have pair := tendsto_retainedIndependentPairV4 D (choices k H) (realized k H hk).1 ξ hr M color
  have h := ((rounded_root_value R hr M).neg).mul
    ((tendsto_const_nhds (x := (incidentVariance D / 2))).mul ((tendsto_const_nhds (x := D.s)).mul pair))
  have e := (finite D K tag domain k H hk ζ color x hx).add h
  simpa only [M,R,ξ,rootPhysicalSlope,sub_add_cancel,zero_add] using e

end SKUpper.Marked
