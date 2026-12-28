module
public import SKUpper.Definitions.ReceiverBinding
public import SKUpper.Definitions.Local.III.SignedSummands

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory
open QuantitativePaper
namespace SKUpper

def receivingSpinKernel (D : Trial) (z : Level) (g : Couplings D.N) (x : Fin D.N → ℝ) :
    Measure (Configuration D.N) :=
  QuantitativeFollowup.cavityVectorEndpointSpinKernel (n := D.N)
    D.profile.val D.β (oldTime D) (oldTimeBound D) z ((g, 0), WithLp.toLp 2 x)

def receivingPairKernel (D : Trial) (z : Level) (g : Couplings D.N) (x : Fin D.N → ℝ) :
    Measure (Configuration D.N × Configuration D.N) :=
  let P := receivingSpinKernel D z g x
  P.prod P

def receivingOneChildMean (D : Trial) (d : Level) (g : Couplings D.N)
    (x : Fin D.N → ℝ) (b : Configuration D.N) : ℝ :=
  ∫ a, overlap D.N b a ∂receivingSpinKernel D d g x

structure ReceivingSubfields (Ω : Type) where
  early : MeasurableSpace Ω
  entering : MeasurableSpace Ω
  kept : MeasurableSpace Ω

end SKUpper
