module
public import SKUpper.Statements.I.ObjectiveSecant
public import SKUpper.Statements.I.FixedTrialSecant
public import SKUpper.Assemblies.I.OrdinaryAttainment

@[expose] public section
noncomputable section
namespace SKUpper

theorem objectiveSecant_of_deps : FixedTrialSecantStatement → ObjectiveSecantStatement := by
  intro secant D b hpos hallow ρ' hρ'
  have hρ'closed : ρ' ∈ Set.Icc (0 : ℝ) 1 := ⟨D.timeRange.1.trans hρ'.1, hρ'.2⟩
  have htest := fieldMinimum_le_trial (atFieldTime D ρ' hρ'closed)
  have htangent := (secant D).2 hpos ρ' hρ'
  have hexcess := hallow.2
  change fieldMinimum D.N D.β ρ' D.s ≤
    fieldFunctional D.N D.β ρ' D.s D.profile.val at htest
  unfold trialObjectiveExcess trialValue fieldSpeed at hexcess
  linarith only [htest, htangent, hexcess]

end SKUpper
