module
public import SX.EarlyLong.Tests.Geometry
public import UpperSharp

@[expose] public section
open Filter MeasureTheory Set SKUpper
namespace SKSharp.EL
noncomputable section
open UpperFlank BudgetScale

namespace Row
variable {β : ℝ} {K : Constants β} (x : Row K)

def factor (R : ℝ) := R * logSize x.D.N ^ R

def Comparison (R : ℝ) : Prop :=
  paddedDefect x.D ≤ x.factor R*x.site.M^(-(2/3:ℝ)) ∧
  ∃ δ, MomentComparison x.D R δ ∧ δ^2/x.D.s ≤ x.factor R ∧
    δ ≤ x.factor R*x.site.M^(-(2/15:ℝ))

structure Prepared (R : ℝ) : Prop where
  band : ∃ y : Band β R K.far, y.s = x.site ∧ y.η = x.original ∧ y.i = x.i
  stable : x.D.ρ ≤ stableStart x.D.N
  widths : x.H ≤ x.W
  comparison : x.Comparison R
  cover : 1 + Real.sqrt 2 ≤ x.factor R
  dom : x.original ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i)

def Survives : Prop :=
  MeasurableSet x.keep ∧ ∀ q ∈ x.keep,
    q ∈ (hardNear x.D x.i K.far ∩ freeSupport x.D) ∩ physicalInterior ∧
    |rightCurvature x.D (varianceMap x.D q)| ≤ 2*x.B ∧
    |imageMultiplier x.D (varianceMap x.D q)-1| ≤ x.D.ρ/4

def Mean (C k : ℝ) : Prop :=
  ∃ P : Level → ℝ, EarlyNearMeanInput x.D x.original x.i K.far false C k P

end Row

def DefectScaleStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ C W K₀ B : ℝ, 0 < C → 1 ≤ W → 1 ≤ K₀ → 0 < B →
  ∃ R : ℝ, 1 ≤ R ∧ ∀ K : Constants β, ∀ x : Row K,
    x.D.ρ*defect x.D ≤ C*(pressureBudget x.D.N*x.A^(1/3:ℝ)) →
    let δ := W*pressureWidth x.D
    MomentComparison x.D K₀ δ → δ^2/x.D.s ≤ B →
    MomentComparison x.D R δ ∧ δ^2/x.D.s ≤ R ∧ δ ≤ R*x.site.M^(-(2/15:ℝ)) ∧
    paddedDefect x.D ≤ R*x.site.M^(-(2/3:ℝ)) ∧ 1+Real.sqrt 2 ≤ x.factor R ∧
    x.Comparison R

def RowScalesStatement : Prop :=
  ∀ β : ℝ, ∀ K : Constants β, ∀ x : Row K,
    x.D.ρ ≤ stableStart x.D.N ∧ x.H ≤ x.W

def OriginalStatement : Prop :=
  ∀ β : ℝ, ∀ K : Constants β, ∀ x : Row K,
    x.original ≤ (freeMeasure x.D).restrict (hardNear x.D x.i K.far ∩ physicalInterior) ∧
    x.original ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) ∧
    x.original.real univ ≤ 2*x.v

def PrepareStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β, ∃ R : ℝ, 1 ≤ R ∧
    ∀ᶠ n : ℕ in atTop, ∀ x : Row K, x.D.N = n → x.Prepared R

def SupplyStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ (K : Constants β) (R : ℝ), 1 ≤ R →
    ∃ C k : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      ∀ x : Row K, x.D.N = n → x.Prepared R → x.site.L ≤ x.A →
      FreshAt x.D x.i (C*x.site.L^k)

def TailStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β, ∃ T : ℝ, 0 ≤ T ∧
    ∀ᶠ n : ℕ in atTop, ∀ x : Row K, x.D.N = n → x.site.L ≤ x.A →
    x.original ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) →
    Integrable (clipTailAt x.D x.H) x.original ∧
    (∫ q, clipTailAt x.D x.H q ∂x.original) ≤
      T*(radius x.D.N)^2*x.A^(-(1001/1000:ℝ))

def CutoffStatement : Prop :=
  ∀ (s : Site) (k A : ℝ), 0 ≤ k → s.L^(2000*(k+1)) ≤ A →
    s.L ≤ A ∧ s.L^k ≤ A^(1/2000:ℝ)

def SurvivorStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β, ∀ C k : ℝ, 1 ≤ C → 0 ≤ k →
    ∀ᶠ n : ℕ in atTop, ∀ x : Row K, x.D.N = n → x.site.L^(2000*(k+1)) ≤ x.A →
    x.original ≤ (freeMeasure x.D).restrict (cdfBand x.D x.i) →
    x.Mean C k → x.Survives

def GenerationStatement : Prop :=
  ∀ β : ℝ, ∀ K : Constants β, ∀ (x : Row K) (R : ℝ),
    x.Prepared R → x.site.L ≤ x.A → x.Survives → x.Geometry R

def MeanStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ R far c d : ℝ, 1 ≤ R → 0 < far → 0 ≤ c →
    ∃ C k : ℝ, 1 ≤ C ∧ 0 ≤ k ∧ ∀ᶠ n : ℕ in atTop,
      ∀ x : Band β R far, x.s.D.N = n → FreshAt x.s.D x.i (c*x.s.L^d) →
      ∃ P, EarlyNearMeanInput x.s.D x.η x.i far false C k P

def ReadyStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ K : Constants β, ∃ C k R : ℝ, 1 ≤ C ∧ 0 ≤ k ∧ 1 ≤ R ∧
    ∀ᶠ n : ℕ in atTop, ∀ x : Row K, x.D.N = n → x.site.L^(2000*(k+1)) ≤ x.A →
    x.Mean C k ∧ x.Geometry R

end
end SKSharp.EL
