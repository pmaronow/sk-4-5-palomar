module
public import SKUpper.Statements.IV.ActualCurvature
public import SKUpper.Statements.IV.ActualCurvatureSupport

@[expose] public section
noncomputable section

open Set

namespace SKUpper

def ActualCurvatureNativeThirdMomentLowerV2Statement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ L : ℝ, 0 < L ∧
    ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ μ : Paper.ParisiMeasure,
      ∀ p ∈ Icc (0 : ℝ) (1 / (64 * β ^ 2)), L * p ≤ actualScalarCurvatureA d μ p

def ActualCurvatureLowerRootCurvatureV2Statement : Prop :=
  ∀ β : ℝ, 1 < β →
    ∃ q ∈ Ioo (0 : ℝ) 1, FRSB.parisiSupport (FRSB.parisiMinimizer β 0) = Icc 0 q ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
        ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ μ : Paper.ParisiMeasure, ∀ p : Paper.Overlap,
          (p : ℝ) ≤ min (q/2) (1 / (64 * β ^ 2)) →
          c * (p : ℝ) - C * Paper.parisiCDF μ p ≤ actualScalarRightCurvature d μ p

def ActualCurvatureV2Statement : Prop :=
  ActualCurvatureActualSpeedJetsStatement ∧ ActualCurvatureCurvatureIntervalStatement ∧
  ActualCurvatureRightCurvatureTraceStatement ∧ ActualCurvatureLowerRootCurvatureV2Statement ∧
  ActualCurvatureNearCurvatureVariationStatement

end SKUpper
