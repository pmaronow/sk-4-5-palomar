module
public import SKUpper.Definitions.Physical
public import FourPapersCommon.FiniteCascadeTreeRecords

@[expose] public section
noncomputable section
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology BigOperators NNReal ENNReal Classical
namespace SKUpper

open FourPapersCommon QuantitativePaper

structure CascadeRow (m : ℕ) where
  μ : Paper.ParisiMeasure
  s : ℝ
  bondVar : Edge m → ℝ
  bondShift : Edge m → ℝ
  clock : Fin m → Level → ℝ

def twoProbeRow (D : Trial) (ζ : Fin 2 → Level) : CascadeRow ((D.N-1)+2) :=
  let n := D.N-1
  let z := fun (i : ℕ) => if i = n then (ζ 0:ℝ) else (ζ 1:ℝ)
  { μ := D.profile.val, s := D.s, bondShift := fun _ => 0
    bondVar := fun e => if e.val.2.val < n then D.β^2*oldTime D/(D.N:ℝ)
      else if e.val.1.val < n then z e.val.2.val*incidentVariance D/(n:ℝ) else 0
    clock := fun i q => fieldSpeed D.β D.ρ*(q:ℝ) +
      (if i.val < n then 0 else (1-z i.val)*incidentVariance D*extendedMean D q) }

def columnRow (D : Trial) (θ : Fin D.N → ℝ) : CascadeRow (D.N+1) :=
  { μ := D.profile.val, s := D.s
    bondVar := fun e => if e.val.2.val < D.N then D.β^2*oldTime D/(D.N:ℝ) else 0
    bondShift := fun e => if h : e.val.1.val < D.N ∧ e.val.2.val = D.N then θ ⟨_,h.1⟩ else 0
    clock := fun i q => if i.val < D.N then fieldSpeed D.β D.ρ*(q:ℝ)
      else scalarSpeed D*(varianceMap D q:ℝ) }

def rowEnergy {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ)
    (σ : Configuration m) :=
  (∑ i, x i * Paper.spinSign (σ i)) +
  ∑ e : Edge m, (Real.sqrt (R.bondVar e)*g e+R.bondShift e) *
    Paper.spinSign (σ e.val.1) * Paper.spinSign (σ e.val.2)

def edgeField {m : ℕ} (R : CascadeRow m) (a : Level) (x : Fin m → ℝ)
    (w : VectorBrownianSample m) (q : Level) (i : Fin m) :=
  x i + Paper.canonicalBrownian (R.clock i q - R.clock i a).toNNReal (w i)

def gridPotential {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level) (k : ℕ) :
    ℕ → (Fin m → ℝ) → ℝ
  | 0, x => Real.log (∑ σ : Configuration m, Real.exp (rowEnergy R g x σ))
  | j+1, x =>
    let grid := fun (i : ℕ) => projIcc 0 1 (by norm_num) (1-(1-(a:ℝ))*(i:ℝ)/(k:ℝ))
    let l := grid (j+1)
    let r := grid j
    let mass := Paper.parisiCDF R.μ l
    let u := fun w => gridPotential R g a k j (edgeField R l x w r)
    if mass = 0 then ∫ w, u w ∂vectorBrownianMeasure m else
      Real.log (∫ w, Real.exp (mass*u w) ∂vectorBrownianMeasure m)/mass

def rowPotential {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a : Level) (x : Fin m → ℝ) :=
  limUnder atTop (fun k : ℕ => gridPotential R g a (2^k) (2^k) x)

def freshEdge {m : ℕ} (R : CascadeRow m) (g : Couplings m) (a b : Level)
    (x : Fin m → ℝ) : Measure (VectorBrownianSample m) :=
  let U := rowPotential R g
  let ν := QuantitativeFollowup.parisiFreeMeasure R.μ R.s
  let leftMass := (R.μ : Measure Level).real (Iio b)
  (vectorBrownianMeasure m).withDensity (fun w => ENNReal.ofReal (Real.exp
    (if a = b then 0 else leftMass*U b (edgeField R a x w b) -
       Paper.parisiCDF R.μ a*U a x - ∫ q in Ioo a b, U q (edgeField R a x w q) ∂ν)))

def rootNormalizer {m : ℕ} (R : CascadeRow m) :=
  ∫ g, Real.exp (R.s*rowPotential R g 0 0) ∂QuantitativePaper.couplingLaw m

def rowRoot {m : ℕ} (R : CascadeRow m) := (QuantitativePaper.couplingLaw m).withDensity
  (fun g => ENNReal.ofReal (Real.exp (R.s*rowPotential R g 0 0)/rootNormalizer R))

def rowGibbs {m : ℕ} (R : CascadeRow m) (g : Couplings m) (x : Fin m → ℝ) :
    Measure (Configuration m) :=
  Measure.count.withDensity (fun σ => ENNReal.ofReal
    (Real.exp (rowEnergy R g x σ) / ∑ τ : Configuration m, Real.exp (rowEnergy R g x τ)))

def treeContinuation {m j : ℕ} (R : CascadeRow m) (g : Couplings m) (q : ℕ → Level)
    (T : FiniteTerminalGenealogy j) (x : Fin m → ℝ) :
    Measure (FiniteTerminalGenealogy.Records (VectorBrownianSample m) (Configuration m) T) :=
  match T with
  | .leaf => rowGibbs R g x
  | .fork S U => (treeContinuation R g q S x).prod (treeContinuation R g q U x)
  | @FiniteTerminalGenealogy.advance d U =>
    (freshEdge R g (q (d+1)) (q d) x).bind (fun w =>
      (treeContinuation R g q U (edgeField R (q (d+1)) x w (q d))).map (fun y => (w,y)))
termination_by structural T

def rawLaw {m j : ℕ} (R : CascadeRow m) (q : ℕ → Level) (T : FiniteTerminalGenealogy j) :=
  (rowRoot R).bind (fun g => (treeContinuation R g q T 0).map (fun y => (g,y)))

def RawNormalizationStatement : Prop :=
  ∀ (D : Trial) (K : Constants D.β) (tag : TrialClass), 2 ≤ D.N → SectionFive D K tag →
    ∀ ζ : Fin 2 → Level, 0 < rootNormalizer (twoProbeRow D ζ) ∧
    ∀ (j : ℕ) (q : ℕ → Level) (T : FiniteTerminalGenealogy j),
      q 0 = 1 → Antitone q → q j = 0 →
        IsProbabilityMeasure (rawLaw (twoProbeRow D ζ) q T)

def AdmissibleRow {m : ℕ} (R : CascadeRow m) : Prop :=
  R.s ∈ Ioo (0:ℝ) 1 ∧ R.μ ∈ QuantitativePaper.scalarFloor R.s ∧
  (∀ e, 0 ≤ R.bondVar e) ∧ ∀ i, R.clock i 0 = 0 ∧ Monotone (R.clock i) ∧
    ∃ C : ℝ≥0, LipschitzWith C (R.clock i)

def RowKernelStatement : Prop :=
  ∀ (m : ℕ) (R : CascadeRow m), AdmissibleRow R →
    IsProbabilityMeasure (rowRoot R) ∧
    Measurable (fun z : Couplings m × (Fin m → ℝ) => rowGibbs R z.1 z.2) ∧
    (∀ g x, IsProbabilityMeasure (rowGibbs R g x)) ∧
    (∀ (j : ℕ) (q : ℕ → Level) (T : FiniteTerminalGenealogy j),
      Measurable (fun z : Couplings m × (Fin m → ℝ) => treeContinuation R z.1 q T z.2) ∧
      (q 0 = 1 → Antitone q → ∀ g x, IsProbabilityMeasure (treeContinuation R g q T x))) ∧
    (∀ (g : QuantitativePaper.Couplings m) (a b : Level) (x : Fin m → ℝ), a ≤ b →
      IsProbabilityMeasure (freshEdge R g a b x)) ∧
    (Measurable (fun z : QuantitativePaper.Couplings m × Level × Level × (Fin m → ℝ) =>
      freshEdge R z.1 z.2.1 z.2.2.1 z.2.2.2)) ∧
    0 < rootNormalizer R ∧ ∀ (j : ℕ) (q : ℕ → Level) (T : FiniteTerminalGenealogy j),
      q 0 = 1 → Antitone q → q j = 0 → IsProbabilityMeasure (rawLaw R q T)

inductive Attachment
  | oldOld | oldFresh | separateFresh | commonFresh | strictFuture | independentPair

end SKUpper
