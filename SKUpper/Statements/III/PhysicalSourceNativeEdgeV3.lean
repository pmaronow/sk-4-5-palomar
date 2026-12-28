module
public import SKUpper.Statements.III.PhysicalSourceEndpointV3

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal
namespace SKUpper
open QuantitativePaper

def physicalNativeTail (D : Trial) (g : Couplings D.N) (q : Level) (x : Fin D.N → ℝ) : ℝ :=
  vectorMeasureTailPotential D.profile.val D.β (oldTime D) q (g, 0) (WithLp.toLp 2 x)

def physicalNativeActionEndpoint (D : Trial) (g : Couplings D.N) (a b : Level)
    (x : Fin D.N → ℝ) : Measure (Fin D.N → ℝ) :=
  let X := edgeField (physicalRow D) a x
  let U := physicalNativeTail D g
  ((vectorBrownianMeasure D.N).withDensity (fun w => ENNReal.ofReal (Real.exp
    (if a = b then 0 else
      (D.profile.val : Measure Level).real (Iio b) * U b (X w b) -
      cdf D a * U a x - ∫ r in Ioo a b, U r (X w r) ∂freeMeasure D)))).map (fun w => X w b)

def PhysicalSourceNativeTailV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ g q x, rowPotential (physicalRow D) g q x = physicalNativeTail D g q x

def PhysicalSourceNativeActionV3Statement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), sourceTestDomain D K tag →
    ∀ (g : Couplings D.N) (a b : Level) (x : Fin D.N → ℝ), a ≤ b →
      physicalNativeActionEndpoint D g a b x =
        (vectorWienerMeasure D.N).map (physicalNativeEdgeField D g a b x)

end SKUpper
