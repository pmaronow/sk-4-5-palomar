module
public import SX.Errors.Interface
public import SX.EarlyLong.Tests.Projection
public import USecondRangePrices

@[expose] public section
open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
namespace SKSharp.EL
noncomputable section
open UpperFlank Heat Heat.Sites Heat.MarkedNames Cavity

structure Site where
  D : Trial
  m : ℕ
  hm : 0 < m
  size : D.N = m+1
  time : D.ρ ∈ Ioo (0:ℝ) 1
  clock : VarianceClockGeometry D
  transport : VarianceClockMassTransport D

def pool : Labels := Finset.range 4
def emptyTimes (q : Level) : JointTimes 0 := (Fin.elim0,q)

namespace Site
variable (s : Site)
def Q := CompactRow.ofTrial s.D s.hm s.time (WeakClock.of_upper s.clock)
def term (i : Fin 8) (q : Level) : ℝ :=
  jointTerms s.D s.time.1 s.Q pool 3 (emptyTimes q) (fun _ => 1) i
def rest (q : Level) : ℝ :=
  combRestorationResidual s.D s.time.1 s.Q (none,false) (none,true)
    (fun _ => 1) (fun _ => 1) (jointTree (emptyTimes q)) pool 3
def M := clockMass s.D.N s.D.β s.D.ρ
def L := logSize s.D.N
def variance (q : Level) : ℝ := ∫ ω, (centeredSelf s.D q ω)^2 ∂physicalLaw s.D
def predictor (q : Level) : ℝ :=
  (blend s.D)^2/2 * rightCurvature s.D (varianceMap s.D q) * s.variance q
def thermal (q : Level) : ℝ := s.term 5 q - s.predictor q
def error (q : Level) : ℝ := -(s.term 4 q + s.thermal q + s.term 6 q + s.rest q)
end Site

def MeanSignTestStatement : Prop :=
  NormalizeStatement → ExpandStatement → ∀ (s : Site) (q : Level),
    prescribedOriginal s.D q → ∀ P : Level → ℝ, P (varianceMap s.D q) = -s.term 3 q →
    earlyCorrectedMean s.D P q = s.error q - s.predictor q

def BinaryTestStatement : Prop :=
  SeedParityStatement → ∀ β : ℝ, 1 < β → ∃ c : ℝ, 0 ≤ c ∧ ∀ s : Site, s.D.β = β →
    ∀ q : Level, prescribedOriginal s.D q →
    |s.thermal q| ≤ c * (cdf s.D q + (varianceMap s.D q : ℝ)) * physicalThermalSquare s.D q

def ClipTestStatement : Prop :=
  ClipSeedStatement → ∀ (s : Site) (q p : Level), prescribedOriginal s.D q →
    prescribedOriginal s.D p → q ≤ p → ∀ H : ℝ, 0 < H →
      let F := fun w : Fin 4 → Configuration s.D.N => centeredPairClipAt s.D H q (w 0) (w 1)
      let T := jointClipTree p q
      jointExpect s.D s.time.1 T F = 0 ∧
        jointExpect s.D s.time.1 T (timesOverlap F 2 3) = clippedCovarianceAt s.D H p q

def NewPairTestStatement : Prop :=
  JointSlotsStatement → SpineReadoutStatement → ∀ (s : Site) (q : Level),
    prescribedOriginal s.D q →
    let x : JointTimes 1 := (fun _ => q,q)
    let G : JointTest 1 s.D.N := fun w =>
      overlap s.D.N (w (some 0,false)) (w (some 0,true)) - expectedSelfOverlap s.D q
    jointSideAverage s.D x G =ᵐ[Path.law s.D] centeredSelf s.D q ∧
    jointExpect s.D s.time.1 (jointTree x) (timesOverlap G (none,false) (none,true)) =
      s.variance q

def MaskTestStatement : Prop :=
  ∀ (s : Site) (η : Measure Level) (P : Level → ℝ) (c k : ℝ),
    η ≤ freeMeasure s.D → 1 ≤ c → 0 ≤ k →
    (∀ᵐ q ∂η, earlyCorrectedMean s.D P q = s.error q - s.predictor q) →
    AEStronglyMeasurable s.predictor η →
    Integrable s.error η →
    (∫ q, |s.error q| ∂η) ≤ c*s.L^k*earlyMeanScale s.D false 0 →
    ∀ (j : ℕ) (E : Set Level) (b : ℝ), MeasurableSet E → 0 ≤ b →
    (∀ᵐ q ∂η.restrict E, |rightCurvature s.D (varianceMap s.D q)| ≤ b) →
    let θ := η.restrict E
    s.D.ρ*integratedVariance s.D (η.restrict E-θ) = 0 ∧
    Integrable (earlyCorrectedMean s.D P) θ ∧
    (∫ q, |earlyCorrectedMean s.D P q| ∂θ) ≤
      c*earlyMeanLog s.D false j k*(earlyMeanScale s.D false j+b*integratedVariance s.D θ)
end
end SKSharp.EL
