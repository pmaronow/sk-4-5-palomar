module
public import SKUpper.Definitions.Scales
public import QuantitativePaper.InterpolationEnvelope
public import QuantitativeFollowup.SupportingPrintedFreeQuantile
public import QuantitativeFollowup.VectorMeanOverlap
public import Paper.ParisiPDEFormula

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators ENNReal
namespace SKUpper

abbrev Level := Paper.Overlap

abbrev Profile (s : ℝ) := {μ : Paper.ParisiMeasure // μ ∈ QuantitativePaper.scalarFloor s}

structure Trial where
  N : ℕ
  β : ℝ
  ρ : ℝ
  s : ℝ
  positiveSize : 0 < N
  positiveBeta : 0 < β
  timeRange : ρ ∈ Icc (0:ℝ) 1
  floorRange : s ∈ Ioc (0:ℝ) (1/2)
  profile : Profile s

def oldTime (D : Trial) := 1-D.ρ

def oldTimeBound (D : Trial) : oldTime D ≤ 1 := by unfold oldTime; linarith [D.timeRange.1]

def cdf (D : Trial) := Paper.parisiCDF D.profile.val

def freeMeasure (D : Trial) := QuantitativeFollowup.parisiFreeMeasure D.profile.val D.s

def freeSupport (D : Trial) := (freeMeasure D).support

def freeQuantile (D : Trial) := QuantitativeFollowup.parisiFreeQuantile D.profile.val D.s

def freeRanks (s : ℝ) : Measure ℝ := volume.restrict (Ioo 0 (1-s))

def totalQuantile (μ : Paper.ParisiMeasure) := QuantitativeFollowup.parisiOverlapQuantile μ

def fieldFunctional (N : ℕ) (β ρ s : ℝ) (μ : Paper.ParisiMeasure) :=
  QuantitativePaper.vectorMeasureFunctional N μ β (1-ρ) s

def fieldMinimum (N : ℕ) (β ρ s : ℝ) := QuantitativePaper.vectorInterpolationMinimum N β s (1-ρ)

abbrev completedMoment := QuantitativePaper.completedFractionalPressure

abbrev floorValue := QuantitativePaper.constrainedParisiValue

def scalarFunctional (d : ℝ) (μ : Paper.ParisiMeasure) := Paper.parisiPDEFunctional (Real.sqrt d) 0 μ

def scalarExcess (β : ℝ) (μ : Paper.ParisiMeasure) := Paper.parisiPDEFunctional β 0 μ - Paper.parisiPDEValue β 0

def rootWidthTerm (β : ℝ) (μ : Paper.ParisiMeasure) := min 1 (scalarExcess β μ ^ (1/5:ℝ))

def defect (D : Trial) := QuantitativePaper.vectorInterpolationDefect (n := D.N)
  D.profile.val D.s D.β (oldTime D) (oldTimeBound D)

def paddedDefect (D : Trial) := defect D + (D.N:ℝ)⁻¹^2

def expectedSelfOverlap (D : Trial) := QuantitativeFollowup.vectorMeanOverlap (n := D.N)
  D.profile.val D.β (oldTime D) D.s (oldTimeBound D)

def Ordinary (D : Trial) : Prop := ∀ μ : Profile D.s,
  fieldFunctional D.N D.β D.ρ D.s D.profile.val ≤ fieldFunctional D.N D.β D.ρ D.s μ.val

def IsCenter (s : ℝ) (C : ℝ → ℝ) : Prop :=
  Measurable C ∧ MonotoneOn C (Ioo 0 (1-s)) ∧ ∀ w ∈ Ioo 0 (1-s), C w ∈ Icc 0 1

def centerObjective (D : Trial) (C : ℝ → ℝ) (μ : Profile D.s) :=
  fieldFunctional D.N D.β D.ρ D.s μ.val + fieldSpeed D.β D.ρ / 4 *
    ∫ w, ((QuantitativeFollowup.parisiFreeQuantile μ.val D.s w : ℝ) - C w)^2 ∂freeRanks D.s

def Penalized (D : Trial) (C : ℝ → ℝ) : Prop :=
  0 < D.ρ ∧ IsCenter D.s C ∧
    ∀ μ : Profile D.s, centerObjective D C D.profile ≤ centerObjective D C μ

def blockLeft (N i : ℕ) := (i:ℝ)*endpointWidth N

def blockInterior (N : ℕ) (s : ℝ) (i : ℕ) :=
  Ioo (blockLeft N i) (min (1-s) (blockLeft N (i+1)))

def blockBounds (O : Trial) (i : ℕ) : ℝ × ℝ :=
  let m : Measure ℝ := volume.restrict (blockInterior O.N O.s i)
  let q := fun w => (freeQuantile O w : ℝ)
  (essInf q m, essSup q m)

def increasingBlock (O : Trial) (i : ℕ) : Prop :=
  let a := blockLeft O.N i
  let r := min (1 - O.s) (blockLeft O.N (i + 1))
  let b := blockBounds O i
  a < r ∧ (r - a) / centerSlopeDenom O.N O.ρ ≤ b.2 - b.1

def hardBase (O : Trial) (w : ℝ) : ℝ := by
  classical
  let i := ⌊w / endpointWidth O.N⌋₊
  let b := blockBounds O i
  let a := blockLeft O.N i
  let l := min (1-O.s) (blockLeft O.N (i+1)) - a
  let k := centerSlopeDenom O.N O.ρ
  exact if increasingBlock O i ∧ a < w then
    b.1+(w-a)/k+min ((freeQuantile O w : ℝ)-b.1) (b.2-b.1-l/k) else b.1

def rampedCenter (O : Trial) (base : ℝ → ℝ) (w : ℝ) :=
  (1-rampWeight O.N)*base w + rampWeight O.N*w/(1-O.s)

def hardCenter (O : Trial) := rampedCenter O (hardBase O)

def middleCenter (O : Trial) := rampedCenter O (fun w => (freeQuantile O w : ℝ))

def atProfile (D : Trial) (μ : Profile D.s) : Trial := { D with profile := μ }

def HardTrialAgainst (D : Trial) (μ : Profile D.s) : Prop :=
  D.s = scheduledFloor D.N D.β ∧ Ordinary (atProfile D μ) ∧
    Penalized D (hardCenter (atProfile D μ))

def HardTrial (D : Trial) : Prop :=
  ∃ μ : Profile D.s, HardTrialAgainst D μ

def MiddleTrial (D : Trial) : Prop := D.s = scheduledFloor D.N D.β ∧
  ∃ μ : Profile D.s, Ordinary (atProfile D μ) ∧ Penalized D (middleCenter (atProfile D μ))

inductive TrialClass | ordinary | hard | middle

def SectionFive (D : Trial) (K : Constants D.β) (tag : TrialClass) : Prop :=
  1 < D.β ∧ 2 ≤ D.N ∧ (match tag with
    | .ordinary => Ordinary D ∧ 0 < D.ρ ∧ D.ρ < 1 ∧ 1 ≤ clockMass D.N D.β D.ρ
    | .hard => Standing K D.N ∧
        D.ρ ∈ Icc (hardStart D.N) (middleStart D.N K.cutoff) ∧ HardTrial D
    | .middle => Standing K D.N ∧
        D.ρ ∈ Icc (middleStart D.N K.cutoff) (stableStart D.N) ∧ MiddleTrial D)

def uninflatedWidth (D : Trial) := D.s + rootWidthTerm D.β D.profile.val + (D.N:ℝ)⁻¹

def comparisonWidth (D : Trial) (tag : TrialClass) (C k : ℝ) :=
  C * logSize D.N ^ k * (match tag with
    | .hard => D.s + baseDefect D.N D.β D.ρ ^ (1/5 : ℝ) + (D.N:ℝ)⁻¹
    | _ => uninflatedWidth D)

def defectRatio (D : Trial) := 1+D.ρ*defect D/pressureBudget D.N

def middleDefectBudget (D : Trial) (K : Constants D.β) :=
  K.defectFactor * pressureBudget D.N * defectRatio D / D.ρ

end SKUpper
