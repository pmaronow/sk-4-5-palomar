module
public import QuantitativePaper.VectorPosterior
public import QuantitativePaper.VectorHistoryField
public import QuantitativePaper.VectorSpinDisintegration
public import QuantitativeFollowup.FinitePosteriorBL

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set QuantitativePaper QuantitativeFollowup
open SpinGlass.Targets
open scoped ENNReal BigOperators ContDiff InnerProductSpace
namespace SKUpper

structure FinitePinGrid (N k : ℕ) where
  scheme : RSBScheme k
  β : ℝ
  ρ : ℝ
  s : ℝ
  rootAtZero : scheme.q 1 = 0
  betaPositive : 0 < β
  fieldTime : ρ ∈ Ioc 0 1
  floor : s ∈ Ioo 0 1
  floorLeRoot : s ≤ scheme.m 1

def FinitePinGrid.freeMass {N k : ℕ} (G : FinitePinGrid N k) (i : Fin (k+2)) : ℝ :=
  (if i.val = k+1 then 1 else G.scheme.m (i.val+1)) -
    (if i = 0 then G.s else G.scheme.m i.val)

def FinitePinGrid.field {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) (z : VectorGaussianSpace N k) : Field N :=
  let x := vectorEuclideanCoordinates N k z
  (vectorCoordinateHistory G.scheme G.β (1-G.ρ) x i.succ).2 + Real.sqrt ε • x.2 0

def FinitePinGrid.value {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) (z : VectorGaussianSpace N k) (e : Field N) : ℝ :=
  vectorRecursion G.scheme G.β (1-G.ρ) (vectorEuclideanCoordinates N k z).1
    (k+1-i.val) (G.field ε i z + e)

def FinitePinGrid.terminalEnergy {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) (z : VectorGaussianSpace N k) : ℝ :=
  vectorTerminalExponent N G.β (1-G.ρ) (vectorEuclideanCoordinates N k z).1
    (G.field ε (Fin.last (k+1)) z) σ

def FinitePinGrid.rootNormalizer {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) : ℝ :=
  ∫ z, Real.exp (G.s * G.value ε 0 z 0)
    ∂SYK.standardGaussianMeasureOnEuclidean (VectorGaussianIndex N k)

def FinitePinGrid.markedLaw {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ) :
    Measure (VectorGaussianSpace N k × Configuration N) :=
  ((SYK.standardGaussianMeasureOnEuclidean (VectorGaussianIndex N k)).prod Measure.count).withDensity
    (fun (z, σ) => ENNReal.ofReal
      (Real.exp (G.s * G.value ε 0 z 0) / G.rootNormalizer ε *
        (∏ j : Fin (k+1), Real.exp (G.scheme.m (j.val+1) *
          (G.value ε j.succ z 0 - G.value ε j.castSucc z 0))) *
        Real.exp (G.terminalEnergy ε σ z - G.value ε (Fin.last (k+1)) z 0)))

def FinitePinGrid.potential {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) (z : VectorGaussianSpace N k) : ℝ :=
  ‖z‖^2/2 - G.terminalEnergy ε σ z + ∑ i : Fin (k+2), G.freeMass i * G.value ε i z 0

def FinitePinGrid.pinNormalizer {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) : ℝ :=
  ∫ z, Real.exp (-G.potential ε σ z)

def FinitePinGrid.posterior {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) : Measure (VectorGaussianSpace N k) :=
  posteriorDensityMeasure (fun z => G.potential ε σ z + Real.log (G.pinNormalizer ε σ))

def FinitePinGrid.driverHessian {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) (z : VectorGaussianSpace N k) :=
  hessianOperator (fun w => G.value ε i w 0) z

def FinitePinGrid.fieldHessian {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) (z : VectorGaussianSpace N k) :=
  hessianOperator (G.value ε i z) 0

def FinitePinGrid.mixedHessian {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (i : Fin (k+2)) (z : VectorGaussianSpace N k) : Field N →L[ℝ] VectorGaussianSpace N k :=
  fderiv ℝ (fun e => gradient (fun w => G.value ε i w e) z) 0

def FinitePinGrid.inverseEnergy {N k : ℕ} (G : FinitePinGrid N k) (ε : ℝ)
    (σ : Configuration N) (F : VectorGaussianSpace N k → ℝ) (z : VectorGaussianSpace N k) : ℝ :=
  inner ℝ (gradient F z) (Ring.inverse (hessianOperator (G.potential ε σ) z) (gradient F z))

def BoundedSmoothPinTest {N k : ℕ} (F : VectorGaussianSpace N k → Configuration N → ℝ) : Prop :=
  (∀ σ, ContDiff ℝ ∞ (fun z => F z σ)) ∧
  ∃ C : ℝ, ∀ z σ, |F z σ| ≤ C ∧ ‖fderiv ℝ (fun w => F w σ) z‖ ≤ C

def PinGaugeInvariant {N k : ℕ} (F : VectorGaussianSpace N k → Configuration N → ℝ) : Prop :=
  ∀ η σ z, F (vectorGaussianGauge η z) σ = F z (spinGauge η σ)

end SKUpper
