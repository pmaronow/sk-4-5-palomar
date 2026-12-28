module
public import SKUpper.Statements.I.TwoSecantBudget
public import SKUpper.Statements.I.FixedTrialDerivative
public import SKUpper.Statements.I.FixedTrialSecant
public import SKUpper.Assemblies.I.OrdinaryAttainment
public import Mathlib.Analysis.Convex.Deriv

@[expose] public section
noncomputable section
open Set
namespace SKUpper

theorem halfTimeSecant_of_deps :
    FixedTrialDerivativeStatement → FixedTrialSecantStatement → HalfTimeSecantStatement := by
  intro derivative secant D b ht μ htime hallow hordinary
  let Dhalf := atFieldTime D (D.ρ / 2) ht
  let O := atProfile Dhalf μ
  have hhalf : D.ρ / 2 < D.ρ := by linarith [htime.1]
  have hpos : 0 < D.ρ / 2 := div_pos htime.1 (by norm_num)
  have hright := (secant O).2 hpos D.ρ ⟨hhalf.le, htime.2.le⟩
  have hderiv := (derivative D).2.2 htime
  have hleft := (secant D).1.le_slope_of_hasDerivAt ht D.timeRange hhalf hderiv
  rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hhalf)] at hleft
  have hhalfTest := fieldMinimum_le_trial Dhalf
  have hnowTest := fieldMinimum_le_trial (atProfile D μ)
  have hminEq := ordinary_fieldMinimum_eq O hordinary
  have hallowance := hallow.2
  unfold trialObjectiveExcess trialValue fieldSpeed at hallowance
  change fieldFunctional D.N D.β D.ρ D.s μ.val -
    fieldFunctional D.N D.β (D.ρ / 2) D.s μ.val ≤
      (D.ρ - D.ρ / 2) * (D.β ^ 2 / 4 * defect O) at hright
  dsimp [O, Dhalf, atProfile, atFieldTime] at hhalfTest hnowTest hminEq
  have hscale : 0 < D.β ^ 2 * D.ρ := mul_pos (sq_pos_of_pos D.positiveBeta) htime.1
  have hbound : D.β ^ 2 * D.ρ * defect D ≤
      D.β ^ 2 * D.ρ * (defect O + 2 * b ^ 2) := by
    nlinarith only [hleft, hright, hhalfTest, hnowTest, hminEq, hallowance]
  exact le_of_not_gt (fun h => (not_lt_of_ge hbound) (mul_lt_mul_of_pos_left h hscale))

theorem twoSecantBudget_of_deps :
    HalfTimeSecantStatement →
    RightScalarSecantStatement →
    TwoSecantUniformBudgetStatement →
    TwoSecantBudgetStatement :=
  fun half scalar uniform => ⟨half, scalar, uniform⟩

end SKUpper
