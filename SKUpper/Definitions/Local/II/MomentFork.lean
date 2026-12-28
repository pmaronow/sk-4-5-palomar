module
public import SKUpper.Definitions.Local.II.MomentData
public import QuantitativeFollowup.FollowupCavityThreeEndpointLaw

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory QuantitativePaper QuantitativeFollowup FourPapersCommon
namespace SKUpper

abbrev MomentBranch (D : Trial) := VectorState D.N × Configuration D.N

def momentBranchKernel (D : Trial) (q r : Level) :
    Kernel (Sample D) (MomentBranch D) :=
  let x := fun z : Sample D => (z.1.1, vectorMeasureState D.profile.val D.β
    (oldTime D) (oldTimeBound D) (q : ℝ).toNNReal z.1)
  let drift := vectorMeasureDriftData (n := D.N) D.profile.val D.β (oldTime D) (oldTimeBound D)
  let K := independentNoiseKernel (vectorWienerMeasure D.N)
    (fun p : VectorState D.N × VectorWienerPath D.N =>
      (p.1.1, vectorNoiseRestartStatePath drift (Real.sqrt (fieldSpeed D.β D.ρ))
        q p ((r : ℝ) - q)))
  (K ⊗ₖ Kernel.prodMkLeft (VectorState D.N)
      (cavityVectorEndpointSpinKernel D.profile.val D.β (oldTime D) (oldTimeBound D) r)).comap x
    (measurable_fst.fst.prodMk
      ((measurable_vectorMeasureJointState D.profile.val D.β (oldTime D)
        (oldTimeBound D) (q : ℝ).toNNReal).snd.comp measurable_fst))

def momentForkLaw (D : Trial) (q r : Level) :
    Measure (Sample D × (MomentBranch D × MomentBranch D)) :=
  physicalLaw D ⊗ₘ (momentBranchKernel D q r ×ₖ momentBranchKernel D q r)

def physicalThermalSquare (D : Trial) (q : Level) : ℝ :=
  ∫ z, (overlap D.N z.2.1 z.2.2 - selfOverlap D q z.1)^2 ∂replicaLaw D q

end SKUpper
