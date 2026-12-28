module
public import SKUpper.Definitions.Restarts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper
open scoped Classical

abbrev ForkSample (D : Trial) := Sample D ×
  (QuantitativePaper.Configuration D.N × QuantitativePaper.Configuration D.N)

def normalizedMean (D : Trial) (q : Level) (z : Sample D) :=
  (Real.sqrt (D.N:ℝ))⁻¹ • spinMean D q z.1

def centeredOverlap (D : Trial) (q : Level) (y : ForkSample D) :=
  QuantitativePaper.overlap D.N y.2.1 y.2.2 - expectedSelfOverlap D q

def thermalResidual (D : Trial) (q : Level) (y : ForkSample D) :=
  QuantitativePaper.overlap D.N y.2.1 y.2.2 - selfOverlap D q y.1

def thermalSquare (D : Trial) (q : Level) := ∫ y, thermalResidual D q y ^ 2 ∂replicaLaw D q

def selfVariance (D : Trial) (q : Level) := ∫ y, centeredSelf D q y ^ 2 ∂physicalLaw D

def flankMean (D : Trial) (π : Measure Level) := ∫ q, expectedSelfOverlap D q ∂π

def pinScale (D : Trial) (v C k : ℝ) :=
  C*logSize D.N^k/Real.sqrt (clockMass D.N D.β D.ρ*v)

def radialPart {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (w : E) : E :=
  if ‖w‖ = 0 then 0 else min 1 (r/‖w‖) • w

def radialExcess {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (r : ℝ) (w : E) := w-radialPart r w

def regularMiddle (D : Trial) (K : Constants D.β) (v : ℝ) : Prop :=
  K.regularFactor * uninflatedWidth D ≤ v

inductive MarkedTest | oneOriginal | protectedPair

def probeTest (D : Trial) (tag : MarkedTest) (p q : Level) (ζ : Fin 2 → Level) :=
  let n := D.N-1
  let R := twoProbeRow D ζ
  let P := rawLaw R (protectedSchedule p q) protectedTree
  let spins := FourPapersCommon.FiniteTerminalGenealogy.spins
    (E := QuantitativePaper.VectorBrownianSample (n+2))
    (S := QuantitativePaper.Configuration (n+2)) protectedTree
  let probe := fun y : QuantitativePaper.Couplings (n+2) ×
      FourPapersCommon.FiniteTerminalGenealogy.Records _ _ protectedTree =>
    Paper.spinSign ((spins y.2).1.1 ⟨n,by omega⟩) * Paper.spinSign ((spins y.2).1.2 ⟨n,by omega⟩)
  let protectedValue := fun y : QuantitativePaper.Couplings (n+2) ×
      FourPapersCommon.FiniteTerminalGenealogy.Records
        (QuantitativePaper.VectorBrownianSample (n+2)) (QuantitativePaper.Configuration (n+2)) protectedTree =>
    clip (endpointWidth D.N) (QuantitativePaper.overlap n
      (fun i => (spins y.2).2.1 ⟨i.val,by omega⟩)
      (fun i => (spins y.2).2.2 ⟨i.val,by omega⟩) - expectedSelfOverlap D q) - clipMean D q
  match tag with
  | .oneOriginal =>
    let pair : FourPapersCommon.FiniteTerminalGenealogy 2 :=
      .advance (.fork (.advance .leaf) (.advance .leaf))
    let schedule : ℕ → Level := fun j => if j = 0 then 1 else if j = 1 then p else 0
    let draws := FourPapersCommon.FiniteTerminalGenealogy.spins
      (E := QuantitativePaper.VectorBrownianSample (n+2))
      (S := QuantitativePaper.Configuration (n+2)) pair
    ∫ y, Paper.spinSign ((draws y.2).1 ⟨n,by omega⟩) *
         Paper.spinSign ((draws y.2).2 ⟨n,by omega⟩) ∂rawLaw R schedule pair
  | .protectedPair => (∫ y, probe y * protectedValue y ∂P) -
      (∫ y, probe y ∂P) * ∫ y, protectedValue y ∂P

def fourthTaylorTerms (pure mixed : ℝ → ℝ) :=
  (∫ x in (0:ℝ)..1, (1-x)^3/6 * pure x) -
    ∫ x in (0:ℝ)..1, (1-x)^2/2 * mixed x

def quadraticRestoration (initialSlope : ℝ) (second : ℝ → ℝ) :=
  -initialSlope - ∫ x in (0:ℝ)..1, (1-x)*second x

def cubicRestoration (first : ℝ → ℝ) := -(∫ x in (0:ℝ)..1, first x)

end SKUpper
