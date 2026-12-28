module
public import SKUpper.Route.Marked.ThirdNativeQuadraticOriginal
public import SKUpper.Route.Marked.ThirdNativeRestoredScalarDomain

@[expose] public section
noncomputable section
open FourPapersCommon
namespace SKUpper.Route.MarkedHeat.ThirdNative

theorem quadraticRestorationSlope_third_price {D : Trial} {K : Constants D.β} {trial : TrialClass}
    (dom : sourceTestDomain D K trial) {Δ v a : ℝ} (budget : UniformBudgetOn D Δ v a)
    (ha : 0 ≤ a) (tag : MarkedTest) (p q : Level) (original : activeOriginalDomain D tag p q) :
    |quadraticRestorationSlope D tag p q 1 true| ≤
      quadraticThirdConstant D.β * taylorProtectedRate D tag *
        (cube D p + cube D q + taylorThirdIndependentScaleV2 D Δ v a) :=
  quadraticRestorationSlope_third_price_of_scalar dom (restoredScalarBounds_of_sourceDomain dom)
    budget ha tag p q original

end SKUpper.Route.MarkedHeat.ThirdNative
