module
public import SKUpper.Statements.II.EarlierDirectionCovariance
public import SKUpper.Definitions.Local.II.MomentFork

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper
namespace SKUpper

def MomentForkMarginalsStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 0 < D.ρ → ∀ q r : Level, q ≤ r →
    IsProbabilityMeasure (momentForkLaw D q r) ∧
    (momentForkLaw D q r).map (fun z => (z.1, z.2.1.2, z.2.2.2)) = replicaLaw D q ∧
    let observed := fun z : Sample D =>
      ((z.1.1, vectorMeasureState D.profile.val D.β (oldTime D)
        (oldTimeBound D) (r : ℝ).toNNReal z.1), z.2)
    (momentForkLaw D q r).map (fun z => z.2.1) = (physicalLaw D).map observed ∧
    (momentForkLaw D q r).map (fun z => z.2.2) = (physicalLaw D).map observed

def TwoChildResidualForkStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 0 < D.ρ → ∀ q r : Level, q < r →
    let b := fun p : MomentBranch D =>
      vectorMeasureGradient D.profile.val D.β (oldTime D) r p.1.1 p.1.2
    let residual := fun z : Sample D × (MomentBranch D × MomentBranch D) =>
      overlap D.N z.2.1.2 z.2.2.2 - inner ℝ (b z.2.1) (b z.2.2) / (D.N : ℝ)
    MemLp residual 2 (momentForkLaw D q r) ∧
    Real.sqrt (∫ z, (residual z)^2 ∂momentForkLaw D q r) ≤ 2 / Real.sqrt (elapsedClock D q r)

def TwoChildResidualRootStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 0 < D.ρ →
    longitudinal D 0 = 0 ∧ physicalThermalSquare D 0 = meanCovarianceSquare D 0

def TwoChildResidualStatement : Prop :=
  EarlierDirectionCovarianceStatement ∧ MomentForkMarginalsStatement ∧
    TwoChildResidualForkStatement ∧ TwoChildResidualRootStatement

end SKUpper
