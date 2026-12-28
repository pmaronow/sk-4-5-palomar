module
public import SKUpper.Definitions.Local.III.Column

@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
open QuantitativePaper
namespace SKUpper

def PhysicalColumnFullSiteHeatStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    ∀ p q : Level, p ∈ freeSupport D ∩ physicalInterior →
      q ∈ freeSupport D ∩ physicalInterior → q ≤ p →
      HasDerivWithinAt
        (fun a : ℝ => columnHeatCovariance D p q (projIcc 0 1 (by norm_num) a))
        (incidentVariance D / (2 * (D.N : ℝ)) *
          ∑ i : Fin D.N, deriv (deriv (fun t => columnCovariance D p q (columnDirection i t))) 0)
        (Icc 0 1) 0

def PhysicalColumnPrivateKernelFirstDerivativeStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    ∀ (q : Level), q ∈ physicalInterior → ∀ (g : Couplings (D.N + 1))
      (x : Fin (D.N + 1) → ℝ) (i : Fin D.N),
      let P := (columnFutureLaw D 0 g q x).prod (columnFutureLaw D 0 g q x)
      let S := columnChildPairScore D i g q x
      let J := fun y => columnProtectedTest D q y - columnProtectedConditional D 0 g q x
      (∀ θ : Fin D.N → ℝ, columnFutureLaw D θ g q x =
        (columnFutureReference D).withDensity (fun y =>
          ENNReal.ofReal (Real.exp (columnFutureLogLikelihood D θ g q x y)))) ∧
      Integrable S P ∧ Integrable (fun y => J y * S y) P ∧
      (∫ y, S y ∂P) = 0 ∧
      HasDerivAt (fun t : ℝ => columnProtectedConditional D (columnDirection i t) g q x)
        (∫ y, J y * S y ∂P) 0

def PhysicalColumnPrivateKernelSecondDerivativeStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    ∀ (q : Level), q ∈ physicalInterior → ∀ (g : Couplings (D.N + 1))
      (x : Fin (D.N + 1) → ℝ) (i : Fin D.N),
      let P := (columnFutureLaw D 0 g q x).prod (columnFutureLaw D 0 g q x)
      let S := columnChildPairRelativeHessian D i g q x
      let J := fun y => columnProtectedTest D q y - columnProtectedConditional D 0 g q x
      Integrable S P ∧ Integrable (fun y => J y * S y) P ∧
      (∫ y, S y ∂P) = 0 ∧
      HasDerivAt (deriv (fun t : ℝ => columnProtectedConditional D (columnDirection i t) g q x))
        (∫ y, J y * S y ∂P) 0

def PhysicalColumnCommonDensityCancellationStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    ∀ p q : Level, p ∈ physicalInterior → q ∈ physicalInterior → q ≤ p → ∀ i : Fin D.N,
      let P := columnStemLaw D 0 p
      let f := fun t (g : ColumnStemSample D) => columnActiveConditional D p (columnDirection i t) g
      let H := fun g : ColumnStemSample D =>
        columnProtectedConditional D 0 g.1 q (edgeField (columnRow D 0) 0 0 g.2 q)
      let L := fun t (g : ColumnStemSample D) => columnStemLogDensity D p (columnDirection i t) g
      let A := fun g => deriv (fun t => L t g) 0
      let B := fun g => (A g)^2 + deriv (deriv (fun t => L t g)) 0
      let integrand := fun g =>
        (H g - ∫ z, H z ∂P) *
          (deriv (deriv (fun t => f t g)) 0 + 2 * A g * deriv (fun t => f t g) 0 +
            B g * (f 0 g - ∫ z, f 0 z ∂P))
      Integrable integrand P ∧
      (∫ z, A z ∂P) = 0 ∧ (∫ z, B z ∂P) = 0 ∧ (∫ z, A z * H z ∂P) = 0 ∧
      (deriv (deriv (fun t => columnStemCovariance D p q (columnDirection i t) 0)) 0) =
        ∫ z, integrand z ∂P

def PhysicalColumnProtectedRowCovarianceStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), SectionFive D K tag →
    ∀ p q : Level, p ∈ physicalInterior → q ∈ physicalInterior → q ≤ p →
      ∀ θ : Fin D.N → ℝ, columnCovariance D p q θ = columnStemCovariance D p q θ θ

end SKUpper
