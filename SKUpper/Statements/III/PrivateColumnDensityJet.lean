module
public import SKUpper.Definitions.Local.III.Column

@[expose] public section
noncomputable section
open MeasureTheory Set QuantitativePaper
namespace SKUpper

def columnPrivatePairDensity (D : Trial) (i : Fin D.N) (g : Couplings (D.N + 1))
    (q : Level) (x : Fin (D.N + 1) → ℝ) (t : ℝ) (y : ColumnFuture D × ColumnFuture D) : ℝ :=
  let L := columnFutureLogLikelihood D (columnDirection i t) g q x
  Real.exp (L y.1 + L y.2)

def PrivateColumnDensityJetStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    (D.profile.val : Measure Level) {1} = 0 →
    ∀ q : Level, q ∈ physicalInterior → ∀ (g : Couplings (D.N + 1))
      (x : Fin (D.N + 1) → ℝ) (i : Fin D.N),
      let μ := (columnFutureReference D).prod (columnFutureReference D)
      let density := columnPrivatePairDensity D i g q x
      let d := fun y => deriv (fun t => density t y)
      let dd := fun y => deriv (d y)
      ∃ ε : ℝ, 0 < ε ∧ ∃ B : ColumnFuture D × ColumnFuture D → ℝ,
        Integrable B μ ∧
        (∀ t ∈ Ioo (-ε) ε, Measurable (density t) ∧
          Measurable (fun y => d y t) ∧ Measurable (fun y => dd y t)) ∧
        ∀ᵐ y ∂μ,
          ContDiffOn ℝ 2 (fun t => density t y) (Ioo (-ε) ε) ∧
          d y 0 = density 0 y * columnChildPairScore D i g q x y ∧
          dd y 0 = density 0 y * columnChildPairRelativeHessian D i g q x y ∧
          ∀ t ∈ Ioo (-ε) ε, |density t y| + |d y t| + |dd y t| ≤ B y

end SKUpper
