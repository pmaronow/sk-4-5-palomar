module
public import SKUpper.Statements.II.RestartInnovationConstantV3
public import SKUpper.Assemblies.II.RestartPhysicalEventProjection

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory QuantitativePaper Set Filter
open scoped NNReal ENNReal Topology

namespace SKUpper

theorem restartConstantEvent_squareTests_of_coefficient_agreement
    {D : Trial} {Ω : Type} [MeasurableSpace Ω] (X : ElapsedExperiment D Ω)
    (a : Level) (hX : X.IsCompatible a) (hρ : 0 < D.ρ)
    (selected : Configuration D.N → Bool)
    {F : Filtration Level (NullMeasurableSpace.instMeasurableSpace (μ := (X.law : Measure Ω)))}
    {p : Level → Ω → ℝ} {ζ ζ₀ : Level → Ω → Field D.N}
    (hc : RestartConstantEventCandidateOn X a (fun _ => selected) F p ζ)
    (hζ : Function.uncurry (α := Level)
        (β := NullMeasurableSpace Ω (X.law : Measure Ω)) ζ =ᵐ[
          (elapsedMeasure a 1).prod (X.law : Measure Ω).completion] Function.uncurry ζ₀)
    (s t : Level) (has : a ≤ s) (hst : s ≤ t)
    (A : Set (NullMeasurableSpace Ω (X.law : Measure Ω)))
    (hSquare :
      let d (σ : Configuration D.N) : ℝ := if selected σ then 1 else 0
      let p₀ (q : Level) (ω : Ω) := physicalRestartSpinMean D d q (X.sample ω)
      (∫ ω in A, (p₀ t ω)^2 - (p₀ s ω)^2 ∂(X.law : Measure Ω).completion) =
        ∫ z in Ioc s t ×ˢ A, ‖ζ₀ z.1 z.2‖^2 ∂(elapsedMeasure a 1).prod (X.law : Measure Ω).completion) :
    (∫ ω in A, (p t ω)^2 - (p s ω)^2 ∂(X.law : Measure Ω).completion) =
      ∫ z in Ioc s t ×ˢ A, ‖ζ z.1 z.2‖^2 ∂(elapsedMeasure a 1).prod (X.law : Measure Ω).completion := by
  let Q := (X.law : Measure Ω).completion
  let d (σ : Configuration D.N) : ℝ := if selected σ then 1 else 0
  let p₀ (q : Level) (ω : Ω) := physicalRestartSpinMean D d q (X.sample ω)
  have hp (q : Level) (haq : a ≤ q) : p q =ᵐ[Q] p₀ q := by
    change p q =ᵐ[(X.law : Measure Ω)] p₀ q
    exact (hc.probability q haq).trans
      (physicalRestartSpinMean_project X a hX hρ d q haq).symm
  have hL : (fun ω => (p t ω)^2 - (p s ω)^2) =ᵐ[Q]
      fun ω => (p₀ t ω)^2 - (p₀ s ω)^2 := by
    filter_upwards [hp t (has.trans hst), hp s has] with ω ht hs
    rw [ht, hs]
  have hR : (fun u : Level × NullMeasurableSpace Ω (X.law : Measure Ω) => ‖ζ u.1 u.2‖^2) =ᵐ[
      (elapsedMeasure a 1).prod Q] fun u => ‖ζ₀ u.1 u.2‖^2 := by
    exact hζ.mono fun u he => congrArg (fun y : Field D.N => ‖y‖^2) he
  exact (integral_congr_ae (ae_restrict_of_ae hL)).trans
    (hSquare.trans (integral_congr_ae (ae_restrict_of_ae hR)).symm)

end SKUpper
