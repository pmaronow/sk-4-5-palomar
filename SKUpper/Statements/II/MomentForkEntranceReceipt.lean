module
public import SKUpper.Statements.II.MomentTailGoals

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory QuantitativePaper
open scoped Classical
namespace SKUpper

def physicalBranchRecord (D : Trial) (r : Level) (z : Sample D) : MomentBranch D :=
  ((z.1.1, vectorMeasureState D.profile.val D.β (oldTime D)
    (oldTimeBound D) (r : ℝ).toNNReal z.1), z.2)

def MomentForkEntranceReceiptStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → 0 < D.ρ → ∀ q r : Level, q ≤ r →
    let μ := physicalLaw D
    let K := momentBranchKernel D q r
    IsMarkovKernel K ∧
    ∀ A : Set (MomentBranch D), MeasurableSet A →
      let F := fun z : Sample D => A.indicator (fun _ => (1 : ℝ)) (physicalBranchRecord D r z)
      (fun z => (K z).real A) =ᵐ[μ] μ[F | observedPast D q] ∧
      (fun z => (K z).real A) =ᵐ[μ] physicalProjection D q F

def MomentForkEntranceReceiptOfDepsStatement : Prop :=
  SpinMomentsBracketsStatement → MomentForkEntranceReceiptStatement

def HighTailWithEntranceOfDepsStatement : Prop :=
  SupportTraceStatement → EarlierDirectionCovarianceStatement → SupportedPairWindowsStatement →
  MomentForkMarginalsStatement → MomentForkEntranceReceiptStatement → HighTailStatement

end SKUpper
