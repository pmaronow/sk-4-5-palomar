module
public import SKUpper.Definitions.Local.IV.ActualCurvature
public import Mathlib.Topology.EMetricSpace.BoundedVariation

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped NNReal ENNReal Topology
namespace SKUpper

def ActualCurvatureActualSpeedJetsStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ μ : Paper.ParisiMeasure,
    (∀ x : ℝ, Paper.parisiPotential (Real.sqrt d) μ (1, x) + Real.log 2 =
      Real.log (2 * Real.cosh x)) ∧
    (∀ j : ℕ, ∀ p ∈ Icc (0 : ℝ) 1, ∀ x : ℝ, FRSB.parisiSpatialJet (Real.sqrt d) μ j p x =
      iteratedDeriv j (fun y => Paper.parisiPotential (Real.sqrt d) μ (p, y)) x) ∧
    (∀ ω : Paper.BrownianSample, ∀ p ∈ Icc (0 : ℝ) 1,
      FRSB.optimalStateReal (Real.sqrt d) μ ω p =
        Real.sqrt d * Paper.canonicalBrownian p.toNNReal ω +
          ∫ s in 0..p, d * Paper.parisiCDF μ s * FRSB.M (Real.sqrt d) μ s ω) ∧
    HexagonPaper.scalarVarianceGamma d μ 0 = 0 ∧
    (∀ p ∈ Icc (0 : ℝ) 1, 0 ≤ HexagonPaper.scalarVarianceK d μ p ∧
      HasDerivWithinAt (HexagonPaper.scalarVarianceGamma d μ)
        (HexagonPaper.scalarVarianceK d μ p) (Icc (0 : ℝ) 1) p)

def ActualCurvatureCurvatureIntervalStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ μ : Paper.ParisiMeasure,
    (∀ p ∈ Icc (0 : ℝ) 1,
      Integrable (fun ω => FRSB.D (Real.sqrt d) μ p ω ^ 2) Paper.canonicalBrownianMeasure ∧
      Integrable (fun ω => FRSB.C (Real.sqrt d) μ p ω ^ 3) Paper.canonicalBrownianMeasure) ∧
    ∀ x y : Paper.Overlap, x ≤ y →
      IntervalIntegrable (actualScalarCurvatureSource d μ) volume x y ∧
      HexagonPaper.scalarVarianceK d μ y - HexagonPaper.scalarVarianceK d μ x =
        d ^ 2 * (∫ p in (x : ℝ)..(y : ℝ), actualScalarCurvatureSource d μ p)

def ActualCurvatureRightCurvatureTraceStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ μ : Paper.ParisiMeasure,
    (∀ p : Paper.Overlap, p < 1 →
      HasDerivWithinAt (HexagonPaper.scalarVarianceK d μ)
        (d ^ 2 * actualScalarCurvatureSource d μ p) (Ici (p : ℝ)) p ∧
      actualScalarRightCurvature d μ p = d ^ 2 * actualScalarCurvatureSource d μ p) ∧
    (ContinuousOn (Paper.parisiCDF μ) (Icc (0 : ℝ) 1) →
      Continuous (actualScalarRightCurvature d μ) ∧
      HasDerivWithinAt (HexagonPaper.scalarVarianceK d μ)
        (d ^ 2 * actualScalarCurvatureSource d μ 1) (Iic (1 : ℝ)) 1 ∧
      (∀ p : Paper.Overlap,
        actualScalarRightCurvature d μ p = d ^ 2 * actualScalarCurvatureSource d μ p) ∧
      ∀ p ∈ Ioo (0 : ℝ) 1,
        HasDerivAt (HexagonPaper.scalarVarianceK d μ)
          (d ^ 2 * actualScalarCurvatureSource d μ p) p)

def ActualCurvatureLowerRootCurvatureStatement : Prop :=
  ∀ β : ℝ, 1 < β →
    ∃ q ∈ Ioo (0 : ℝ) 1, FRSB.parisiSupport (FRSB.parisiMinimizer β 0) = Icc 0 q ∧
      ∃ r ∈ Ioo (0 : ℝ) q, ∃ c C ε : ℝ, 0 < c ∧ 0 < C ∧ 0 < ε ∧
        ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ μ : Paper.ParisiMeasure,
          Paper.parisiPDEFunctional β 0 μ - Paper.parisiPDEValue β 0 + |d - β ^ 2| ≤ ε →
          ∀ p : Paper.Overlap, (p : ℝ) ≤ r →
            c * (p : ℝ) - C * Paper.parisiCDF μ p ≤ actualScalarRightCurvature d μ p

def ActualCurvatureNearCurvatureVariationStatement : Prop :=
  ∀ β : ℝ, 1 < β →
    (∃ C : ℝ, 0 < C ∧
      ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ μ : Paper.ParisiMeasure,
        ∀ x y : Paper.Overlap, x ≤ y →
          (y = 1 → ContinuousOn (Paper.parisiCDF μ) (Icc (0 : ℝ) 1)) →
          eVariationOn (actualScalarRightCurvature d μ) (Icc x y) ≤
            ENNReal.ofReal (C * ((y : ℝ) - (x : ℝ) +
              (Paper.parisiCDF μ y - Paper.parisiCDF μ x)))) ∧
    ∀ C₀ : ℝ, 0 ≤ C₀ → ∃ C : ℝ, 0 < C ∧
      ∀ d ∈ Icc (β ^ 2 / 2) (β ^ 2), ∀ μ : Paper.ParisiMeasure,
        ∀ v : ℝ, 0 ≤ v → ∀ I : Set Paper.Overlap, OrdConnected I →
          (∀ p ∈ I, (p : ℝ) ≤ C₀ * v ∧ Paper.parisiCDF μ p ≤ 2 * v) →
          (1 ∈ I → ContinuousOn (Paper.parisiCDF μ) (Icc (0 : ℝ) 1)) →
          (⨆ p ∈ I, ENNReal.ofReal |actualScalarRightCurvature d μ p|) +
            eVariationOn (actualScalarRightCurvature d μ) I ≤ ENNReal.ofReal (C * v)

end SKUpper
