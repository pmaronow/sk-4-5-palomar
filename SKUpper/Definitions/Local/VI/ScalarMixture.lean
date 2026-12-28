module
public import SKUpper.Definitions.Profile
public import FRSB.ParisiMinimizer
public import FRSB.OptimalDiffusion
public import Paper.ParisiCDFGrid

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace SKUpper

def scalarCDFPrimitive (μ ν : Paper.ParisiMeasure) (q : ℝ) : ℝ :=
  ∫ t in q..1, Paper.parisiCDF μ t - Paper.parisiCDF ν t

def scalarCDFPrimitiveL2 (μ ν : Paper.ParisiMeasure) : ℝ :=
  Real.sqrt (∫ q in (0 : ℝ)..1, scalarCDFPrimitive μ ν q ^ 2)

def IsScalarGridMixture (μ ν : Paper.ParisiMeasure) (n : ℕ)
    (mix : ℝ → Paper.ParisiMeasure) : Prop :=
  mix 0 = Paper.parisiGridMeasure ν n ∧ mix 1 = Paper.parisiGridMeasure μ n ∧
    ∀ θ ∈ Icc (0 : ℝ) 1, ∀ q : ℝ,
      Paper.parisiCDF (mix θ) q =
        Paper.parisiCDF (Paper.parisiGridMeasure ν n) q +
          θ * (Paper.parisiCDF (Paper.parisiGridMeasure μ n) q -
            Paper.parisiCDF (Paper.parisiGridMeasure ν n) q)

end SKUpper
