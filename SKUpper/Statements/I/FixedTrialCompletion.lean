module
public import SKUpper.Native.Dictionary
public import QuantitativePaper.VectorDiagonalMarked
public import QuantitativeFollowup.FollowupCavityThreeEndpointKernel

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace SKUpper

def fixedTrialOffDiagonalFunctional (D : Trial) : ℝ :=
  Real.log (∫ g : QuantitativePaper.Couplings D.N,
    Real.exp (D.s * QuantitativePaper.vectorMeasurePotential D.profile.val D.β
      (oldTime D) (g, 0) 0) ∂QuantitativePaper.couplingLaw D.N) / ((D.N : ℝ) * D.s) -
    fieldSpeed D.β D.ρ / 2 * ∫ q in (0 : ℝ)..1, q * cdf D q

def FixedTrialCompletionStatement : Prop :=
  ∀ D : Trial,
    Integrable (fun g : QuantitativePaper.Couplings D.N =>
      Real.exp (D.s * QuantitativePaper.vectorMeasurePotential D.profile.val D.β
        (oldTime D) (g, 0) 0)) (QuantitativePaper.couplingLaw D.N) ∧
    fieldFunctional D.N D.β D.ρ D.s D.profile.val =
      fixedTrialOffDiagonalFunctional D + completionShift D.N D.β D.ρ D.s ∧
    (∀ (q : Level) (p : QuantitativePaper.Couplings D.N × ℝ) (x : QuantitativePaper.Field D.N),
      QuantitativePaper.vectorMeasureTailPotential D.profile.val D.β (oldTime D) q p x =
        D.β * Real.sqrt (oldTime D) * p.2 +
          QuantitativePaper.vectorMeasureTailPotential D.profile.val D.β (oldTime D) q (p.1, 0) x) ∧
    (physicalLaw D).map QuantitativePaper.vectorRemoveDiagonalMarked =
      (((QuantitativePaper.vectorOffDiagonalOuterLaw D.profile.val D.β (oldTime D) D.s).map
        QuantitativePaper.vectorOffDiagonalCompletion).prod (QuantitativePaper.vectorBrownianMeasure D.N)) ⊗ₘ
          QuantitativePaper.vectorCompletedTerminalKernel D.profile.val D.β (oldTime D) (oldTimeBound D) ∧
    ∀ (q : Level) (z : QuantitativePaper.VectorDisorderBrownianSample D.N),
      let z₀ := QuantitativePaper.vectorRemoveDiagonalSample z
      let X := QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
        (q : ℝ).toNNReal
      let K := QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β
        (oldTime D) (oldTimeBound D) q
      X z = X z₀ ∧ spinMean D q z = spinMean D q z₀ ∧
        spinCovariance D q z = spinCovariance D q z₀ ∧ K (z.1, X z) = K (z₀.1, X z₀)

end SKUpper
