module
public import SKUpper.Definitions.Local.V.SweepPrices

@[expose] public section
noncomputable section
open MeasureTheory
namespace SKUpper

def sweepDepth (D : Trial) (K : Constants D.β) (i : ℕ) : ℕ :=
  rootDepth (bottomWidth D.N D.ρ) K.rootFactor (bandValue D.s i)

def SweepFlankCaps (D : Trial) (h : Hierarchy) (cap p : ℝ) : Prop :=
  ∀ path c (π : ProbabilityMeasure Level), SweepFlankOn h path c π →
    (physicalLaw D).real {z | sweepAmplitude D.N cap * c.width < |windowScore D π z|} ≤
      sweepTolerance D.N p (path.length - 1)

def SweepBottomTails (D : Trial) (K : Constants D.β) (i : ℕ) (E : ExtractionInput)
    (cap p : ℝ) : Prop :=
  let radius := sweepBottomThreshold D.N (bottomWidth D.N D.ρ) (sweepAmplitude D.N cap)
  ∀ z ∈ E.carrier,
    (physicalLaw D).real {ω | radius < |centeredSelf D z ω|} ≤
      8 * (D.N : ℝ)^3 * sweepTolerance D.N p (sweepDepth D K i)

end SKUpper
