module
public import FRSB.CurvatureIdentity
public import HexagonPaper.ScalarVarianceMartingaleDecay

@[expose] public section
noncomputable section
open Set MeasureTheory
namespace SKUpper

def actualScalarCurvatureA (d : ℝ) (μ : Paper.ParisiMeasure) (p : ℝ) : ℝ :=
  ∫ ω, FRSB.D (Real.sqrt d) μ p ω ^ 2 ∂Paper.canonicalBrownianMeasure

def actualScalarCurvatureB (d : ℝ) (μ : Paper.ParisiMeasure) (p : ℝ) : ℝ :=
  ∫ ω, FRSB.C (Real.sqrt d) μ p ω ^ 3 ∂Paper.canonicalBrownianMeasure

def actualScalarCurvatureSource (d : ℝ) (μ : Paper.ParisiMeasure) (p : ℝ) : ℝ :=
  actualScalarCurvatureA d μ p - 2 * Paper.parisiCDF μ p * actualScalarCurvatureB d μ p

def actualScalarRightCurvature (d : ℝ) (μ : Paper.ParisiMeasure) (p : Paper.Overlap) : ℝ :=
  if p = 1 then derivWithin (HexagonPaper.scalarVarianceK d μ) (Iic (1 : ℝ)) 1
  else derivWithin (HexagonPaper.scalarVarianceK d μ) (Ici (p : ℝ)) p

end SKUpper
