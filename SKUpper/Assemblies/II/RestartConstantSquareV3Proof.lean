module
public import SKUpper.Assemblies.II.RestartArbitraryActualSquare
public import SKUpper.Assemblies.II.RestartFiniteSquareCandidateComparison
public import SKUpper.Assemblies.II.RestartFiniteScoreIdentifiesCandidate
public import SKUpper.Assemblies.II.ArbitraryFiniteParisiMesh

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open SpinGlass SpinGlass.Targets
open scoped NNReal ENNReal Topology

namespace SKUpper

theorem restartInnovationConstantSquareV3_of_physical :
    RestartInnovationConstantSquareV3Statement := by
  intro marked D hN hρ hfinite Ω _ X a _ hX selected F p ζ hB hCandidate s t has hst A hA
  classical
  obtain ⟨k, scheme, hScheme, _⟩ := exists_finiteParisiScheme_with_nodes D.profile.val hfinite {a, 1}
  let d (σ : Configuration D.N) : ℝ := if selected σ then 1 else 0
  let p₀ (q : Level) (ω : Ω) := physicalRestartSpinMean D d (max a q) (X.sample ω)
  let ζ₀ := finiteSquareActualCoefficient X a scheme selected
  obtain ⟨hm, _, hp, _⟩ :=
    physicalRestartSpinMean_martingale X a hX hρ F hB.filtration_eq d
  have hη : X.HasStrictFutureScore a 1 (fun _ => selected) p₀ ζ₀ :=
    finiteSchemeRestart_hasStrictFutureScore X a hX marked hN hρ F hB.filtration_eq
      scheme hScheme selected p₀ hm hp
  have hζ := strictFutureScore_coefficient_ae_eq_completion hCandidate.strictFuture hη
  have hAs : MeasurableSet[X.past a s] A := by
    rwa [hB.filtration_eq s, max_eq_right has] at hA
  exact restartConstantEvent_squareTests_of_coefficient_agreement X a hX hρ selected
    hCandidate hζ s t has hst A
    (finiteRestartSquare_actual_completed_rectangle X a hX hρ scheme hScheme selected s t has hst hAs)

end SKUpper
