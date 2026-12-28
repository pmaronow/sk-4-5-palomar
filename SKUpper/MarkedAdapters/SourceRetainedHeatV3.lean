module
public import SKUpper.MarkedAdapters.RetainedHeatCurves
public import SKUpper.MarkedAdapters.NumeratorCovariance
public import SKUpper.MarkedAdapters.RootCovariance

@[expose] public section
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace SKUpper.Marked

def profileMoment (D : Trial) {k : ℕ} (H : HistoryTree k) (ζ : SourceParameters) (color : Fin 2)
    (P : SourceTest D k) (j : ℕ) (x : ℝ) : ℝ :=
  let M := sourceMesh H.original
  let S := M.row (twoProbeRow D (sourceAxis ζ color x)) j
  rootNormalizer S * rowTestValue D S (M.tree H.original j) P

def profileSlope (f : ℕ → ℝ → ℝ) (j : ℕ) : ℝ → ℝ :=
  derivWithin (f j) (Icc 0 1)

def FiniteProfileRegularityV3 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2)
      (P : SourceTest D k) (j : ℕ),
      let F := profileMoment D H ζ color P
      DifferentiableOn ℝ (F j) (Icc 0 1) ∧ ContinuousOn (profileSlope F j) (Icc 0 1)

def FiniteProfileScoreBoundV3 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2)
      (P : SourceTest D k), ∃ B : ℝ, ∀ j x, x ∈ Icc (0:ℝ) 1 →
        ‖profileSlope (profileMoment D H ζ color P) j x‖ ≤ B

def profileSlopeLimit (F : ℕ → ℝ → ℝ) (L : ℝ → ℝ) : Prop :=
  (∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun j => profileSlope F j x) atTop (𝓝 (L x))) ∧
  ContinuousOn L (Icc 0 1)

def rootPhysicalSlope (D : Trial) {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H)
    (color : Fin 2) (ξ : SourceParameters) : ℝ :=
  -(rootNormalizer (twoProbeRow D ξ)) * (incidentVariance D / 2 * (D.s *
    ∫ w, graftValue D ξ color (pairGraft (A.independent w).original) (fun _ => 1) ∂freeRanks D.s))

def withinPhysicalSlope (D : Trial) {k : ℕ} {H : HistoryTree k} (A : AddressedSource D H)
    (color : Fin 2) (P : SourceTest D k) (ξ : SourceParameters) : ℝ :=
  rootNormalizer (twoProbeRow D ξ) * (incidentVariance D / 2 * rankedSourceEvaluation D H.skeleton
    { rankedSourceTests D A ξ color P with independent := fun _ => 0 })

def RootRetainedPairScoreV3 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (choices : SourceChoices D), RealizedSourceChoices D choices →
    ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2),
    profileSlopeLimit (profileMoment D H ζ color (fun _ => 1))
      (fun x => rootPhysicalSlope D (choices k H) color (sourceAxis ζ color x))

def NumeratorRetainedFiveScoresV3 : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (choices : SourceChoices D), RealizedSourceChoices D choices →
    ∀ (k : ℕ) (H : HistoryTree k), 0 < k → ∀ (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k),
    profileSlopeLimit (profileMoment D H ζ color P)
      (fun x => withinPhysicalSlope D (choices k H) color P (sourceAxis ζ color x))

private theorem axis_here (ζ : SourceParameters) (color : Fin 2) :
    sourceAxis ζ color (ζ color : ℝ) = ζ := by
  unfold sourceAxis sourceParameter
  rw [projIcc_of_mem _ (ζ color).property,Function.update_eq_self]

private theorem retained_derivative (reg : FiniteProfileRegularityV3) (bound : FiniteProfileScoreBoundV3)
    (D : Trial) (K : Constants D.β) (tag : TrialClass) (domain : sourceTestDomain D K tag)
    {k : ℕ} (H : HistoryTree k) (hk : 0 < k) (ζ : SourceParameters) (color : Fin 2) (P : SourceTest D k)
    (f L : ℝ → ℝ) (v : ∀ x ∈ Icc (0:ℝ) 1, Tendsto (fun j => profileMoment D H ζ color P j x) atTop (𝓝 (f x)))
    (h : profileSlopeLimit (profileMoment D H ζ color P) L) :
    HasDerivWithinAt f (L (ζ color)) (Icc 0 1) (ζ color) := by
  have hr := reg D K tag domain k H hk ζ color P
  obtain ⟨B,hB⟩ := bound D K tag domain k H hk ζ color P
  apply NumeratorCovariance.hasDerivWithinAt_of_bounded_slope_limits _ _ _ _ B _ (fun j => (hr j).2)
    hB v h.1 h.2 (ζ color).property
  exact fun j x hx => ((hr j).1 x hx).hasDerivWithinAt

theorem rootHeat_of_retainedProfilesV3 (rows : TrialRowsAdmissibleStatement)
    (reg : FiniteProfileRegularityV3) (bound : FiniteProfileScoreBoundV3) (scores : RootRetainedPairScoreV3) :
    SourceRootNormalizerHeatV2 := by
  intro D K tag domain choices realized k H hk ζ color
  let R := fun x => twoProbeRow D (sourceAxis ζ color x)
  have hr x := (rows D K tag domain.2.1 domain.2.2).1 (sourceAxis ζ color x)
  have v (x : ℝ) (_ : x ∈ Icc (0:ℝ) 1) :
      Tendsto (fun j => profileMoment D H ζ color (fun _ => 1) j x) atTop (𝓝 (rootNormalizer (R x))) := by
    let M := sourceMesh H.original
    change Tendsto (fun j => rootNormalizer (M.row (R x) j) *
      rowTestValue D (M.row (R x) j) (M.tree H.original j) (fun _ => 1)) _ _
    simp only [rounded_spin_one D H.original (R x) (hr x) M,mul_one]
    exact rounded_root_value (R x) (hr x) M
  have hh := retained_derivative reg bound D K tag domain H hk ζ color (fun _ => 1)
    (fun x => rootNormalizer (R x)) _ v (scores D K tag domain choices realized k H hk ζ color)
  dsimp only [rootPhysicalSlope] at hh
  simpa only [axis_here] using hh

theorem numeratorHeat_of_retainedProfilesV3 (rows : TrialRowsAdmissibleStatement)
    (reg : FiniteProfileRegularityV3) (bound : FiniteProfileScoreBoundV3) (scores : NumeratorRetainedFiveScoresV3) :
    SourceUnnormalizedMomentHeatV2 := by
  intro D K tag domain choices realized k H hk ζ color P
  have hr x := (rows D K tag domain.2.1 domain.2.2).1 (sourceAxis ζ color x)
  have hh := retained_derivative reg bound D K tag domain H hk ζ color P
    (fun x => rootNormalizer (twoProbeRow D (sourceAxis ζ color x)) *
      originalTestValue D (sourceAxis ζ color x) H.original P) _
    (fun x _ => rounded_numerator_value D H.original P _ (hr x) (sourceMesh H.original))
    (scores D K tag domain choices realized k H hk ζ color P)
  dsimp only [withinPhysicalSlope] at hh
  simpa only [axis_here] using hh

end SKUpper.Marked
