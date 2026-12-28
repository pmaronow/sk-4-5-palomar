module
public import SKUpper.Assemblies.II.RestartArbitraryTerminalMixedAdapter
public import SKUpper.Assemblies.II.RestartFiniteScoreIdentifiesCandidate
public import SKUpper.Assemblies.II.ArbitraryFiniteParisiMesh

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter QuantitativePaper
open scoped ENNReal NNReal

namespace SKUpper

theorem restartInnovationConstantTerminalMixedV3_exact :
    RestartInnovationConstantTerminalMixedV3Statement := by
  intro hMarked D hN hρ hfinite Ω m X a ha hX selected F p ζ hBrown hc
  obtain ⟨k, scheme, hScheme, _⟩ :=
    exists_finiteParisiScheme_with_nodes D.profile.val hfinite ∅
  let d : Configuration D.N → ℝ := fun σ => if selected σ then 1 else 0
  let p₀ (q : Level) (ω : Ω) := physicalRestartSpinMean D d (max a q) (X.sample ω)
  obtain ⟨hpm, _, hp, _⟩ :=
    physicalRestartSpinMean_martingale X a hX hρ F hBrown.filtration_eq d
  have hScore := finiteSchemeRestart_hasStrictFutureScore X a hX hMarked hN hρ F
    hBrown.filtration_eq scheme hScheme selected p₀ hpm hp
  have hζ := strictFutureScore_coefficient_ae_eq_completion hc.strictFuture hScore
  intro s t has hst A hA i
  exact restartConstantEvent_terminalMixed_of_coefficient_agreement X a hX hρ scheme hScheme
    selected hBrown hc hζ s t has hst A hA i

end SKUpper
