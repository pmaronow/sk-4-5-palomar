module
public import SX.EarlyLong.Statements.Seed
public import SX.EarlyLong.Statements.Cubic
public import SX.EarlyLong.Statements.Mixed

@[expose] public section
open Filter MeasureTheory Set SKUpper
namespace SKSharp.EL
noncomputable section
open UpperFlank

def MeanBudgetStatement : Prop :=
  ∀ β R far u a b d : ℝ, 1 < β → 1 ≤ R → 1 ≤ u → 1 ≤ a → 1 ≤ b → 1 ≤ d →
    ∃ C k : ℝ, 1 ≤ C ∧ 0 ≤ k ∧ ∀ x : Band β R far,
      u*defect x.s.D ≤ C*x.s.L^k*x.s.M^(-(2/3:ℝ)) ∧
      rate x.s a / x.s.M + rate x.s b / x.s.M + rate x.s d / x.s.M ≤
        C*x.s.L^k*earlyMeanScale x.s.D false 0

def AdditiveStatement : Prop :=
  ∀ (s : Site) (η : Measure Level) (a b d : ℝ),
    Paid η (s.term 4) a → Paid η s.thermal b →
    Paid η (fun q => s.term 6 q + s.rest q) d → Paid η s.error (a+b+d)

end
end SKSharp.EL
