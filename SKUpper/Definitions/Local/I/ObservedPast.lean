module
public import SKUpper.Definitions.Physical

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace SKUpper

def canonicalObservedState (D : Trial) (q : Level) (z : Sample D) : QuantitativePaper.Field D.N :=
  QuantitativePaper.vectorMeasureState D.profile.val D.β (oldTime D) (oldTimeBound D)
    (q : ℝ).toNNReal z.1

def observedPastOf (D : Trial) (X : Level → Sample D → QuantitativePaper.Field D.N)
    (q : Level) : MeasurableSpace (Sample D) :=
  MeasurableSpace.comap (fun z : Sample D => z.1.1) inferInstance ⊔
    ⨆ r : {r : Level // r ≤ q}, MeasurableSpace.comap (X r.val) inferInstance

def completedObservedPast (D : Trial) (past : Level → MeasurableSpace (Sample D)) (q : Level) :=
  past q ⊔ MeasurableSpace.generateFrom {E : Set (Sample D) | physicalLaw D E = 0}

def restartedSpinPrediction (D : Trial) (F : QuantitativePaper.Configuration D.N → ℝ)
    (q : Level) (z : Sample D) : ℝ :=
  ∫ σ, F σ ∂QuantitativeFollowup.cavityVectorEndpointSpinKernel D.profile.val D.β
    (oldTime D) (oldTimeBound D) q (z.1.1, canonicalObservedState D q z)

end SKUpper
