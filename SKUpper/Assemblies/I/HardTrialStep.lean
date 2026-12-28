module
public import SKUpper.Statements.I.HardTrialStep
public import SKUpper.Assemblies.I.ObjectiveSecant

@[expose] public section
noncomputable section
namespace SKUpper

theorem objectiveAllowance_of_fixedCenterBudget
    {D : Trial} {C : ℝ → ℝ} {b : ℝ} (hpos : 0 < D.ρ) (hb : 0 ≤ b)
    (hbudget : FixedCenterBudget D C b) : ObjectiveAllowance D b := by
  have hspeed : 0 < fieldSpeed D.β D.ρ := mul_pos (sq_pos_of_pos D.positiveBeta) hpos
  have hpenalty : 0 ≤ rankDistanceSq D.s (canonicalFreeRank D) C :=
    MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have h := hbudget.2.1
  have hexcess : 4 * trialObjectiveExcess D ≤ b ^ 2 * fieldSpeed D.β D.ρ := by
    apply (div_le_iff₀ hspeed).mp
    rw [← div_mul_eq_mul_div]
    linarith only [h, hpenalty]
  exact ⟨hb, by linarith only [hexcess]⟩

theorem hardTrialStep_of_deps :
    HardNodeAllowanceStatement →
    HardTrialConstructionStatement →
    ObjectiveSecantStatement →
    HardTrialStepStatement := by
  intro allowance construction secant
  refine ⟨allowance, ?_⟩
  intro D K μ hβ hwindow htrial
  have hpos := htrial.2.2.1
  have hbudget := (construction.2.2 D K μ hβ hwindow htrial).1
  have hb : 0 ≤ hardRadius D.N D.ρ := by
    unfold hardRadius bandScale hardStart endpointWidth rampWeight
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity))
      (div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) D.timeRange.1))) (by positivity)
  exact secant D _ hpos (objectiveAllowance_of_fixedCenterBudget hpos hb hbudget)

end SKUpper
