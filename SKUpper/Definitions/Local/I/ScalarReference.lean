module
public import SKUpper.Definitions.Profile
public import Paper.ParisiHJB
public import FRSB.ParisiMinimizerGeometry
public import FRSB.CurvatureIdentity
public import FRSB.MStochasticSum

@[expose] public section
noncomputable section
open MeasureTheory Set StochasticCalculus
open scoped NNReal BigOperators
namespace SKUpper

abbrev scalarReference (β : ℝ) := FRSB.parisiMinimizer β 0

def scalarReferencePrimitive (β : ℝ) (μ : Paper.ParisiMeasure) (p : ℝ) : ℝ :=
  ∫ z in p..1, Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z

def scalarReferencePrimitiveEnergy (β : ℝ) (μ : Paper.ParisiMeasure) :=
  ∫ p in (0 : ℝ)..1, scalarReferencePrimitive β μ p ^ 2

def scalarReferenceControlShift (β : ℝ) (μ : Paper.ParisiMeasure)
    (ω : Paper.BrownianSample) : ℝ :=
  ∫ z in (0 : ℝ)..1, (Paper.parisiCDF μ z - Paper.parisiCDF (scalarReference β) z) *
    Paper.selectedParisiFeedbackControl β 0 (scalarReference β) z ω

def scalarReferenceWeightedLeftSum (β : ℝ) (hβ : β ≠ 0) (μ : Paper.ParisiMeasure)
    (n : ℕ) : Paper.BrownianSample → ℝ :=
  uniformAdaptedMartingaleLeftSumProcess (Paper.canonicalDiracShiftMartingale β 0)
    (fun p ω => scalarReferencePrimitive β μ p * FRSB.stoppedCurvature β hβ (scalarReference β) p ω)
    1 (n + 1) 1

def scalarReferenceWeightedClock (β : ℝ) (μ : Paper.ParisiMeasure) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1),
    scalarReferencePrimitive β μ (uniformPartitionTime 1 (n + 1) i) ^ 2 *
      ((uniformPartitionTime 1 (n + 1) (i + 1) : ℝ) - uniformPartitionTime 1 (n + 1) i)

end SKUpper
