module
public import SKUpper.Statements.II.RestartInnovationConstantV3
public import SKUpper.Assemblies.II.RestartFiniteScoreIdentifiesCandidate
public import SKUpper.Assemblies.II.ArbitraryFiniteParisiMesh
public import SKUpper.Assemblies.II.RestartPhysicalEventProjection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory QuantitativePaper

namespace SKUpper

theorem restartInnovationConstantCandidateV3 : RestartInnovationConstantCandidateV3Statement := by
  intro hMarked D hn hρ hfinite Ω _ X a _ hX selected F hB
  let d (σ : Configuration D.N) : ℝ := if selected σ then 1 else 0
  let p (q : Level) (ω : Ω) := physicalRestartSpinMean D d (max a q) (X.sample ω)
  let f := X.eventIndicator (fun _ => selected)
  obtain ⟨hm,hc,hp,hmart⟩ := physicalRestartSpinMean_martingale X a hX hρ F hB.filtration_eq d
  have hp' : ∀ q : Level, a ≤ q → p q =ᵐ[(X.law : Measure Ω)] X.project a q f := hp
  obtain ⟨k,s,hScheme,_⟩ := exists_finiteParisiScheme_with_nodes D.profile.val hfinite ∅
  let old (ω : Ω) := (X.sample ω).1.1
  let Y (q : Level) (ω : Ω) := vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    ((max a q : Level):ℝ).toNNReal (X.sample ω).1
  let ζ := finiteSchemeRestartPredictableCoefficient s D.β (oldTime D) old selected Y
  obtain ⟨hζp,hζl⟩ := compatibleFiniteScheme_coefficient_predictable_memLp X a hX F hB.filtration_eq s selected
  have hζs := finiteSchemeRestart_hasStrictFutureScore X a hX hMarked hn hρ
    F hB.filtration_eq s hScheme selected p hm hp'
  exact ⟨p,ζ,hp',.of_forall hc,memLp_constantRestartEvent X a hX selected,hmart,hζp,hζl,hζs⟩

end SKUpper
