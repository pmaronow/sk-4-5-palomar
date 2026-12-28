module
public import SX.Lower.Statements.Costs
public import HeatTwoFullPrice
public import UQExteriorEnergy
public import UQPanelFrame
public import MovingForecastPair
public import HeatCubicIntegratedBudget
public import HeatShiftPanelIntegrate

@[expose] public section

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal

namespace SKSharp.Low
noncomputable section
open Heat Heat.Sites Heat.CompactShape Heat.CompactTree Heat.Spine Heat.Placement
open Heat.MarkedNames Heat.Cubic LowerFork Cavity Thermal Scalar UpperFlank

variable {P : Parameters} {X : Sample P} {i j : ℕ}

abbrev MeanRoute := Route (Name (JointName 0))
def meanLo (z : ℝ × ℝ) := translatedMark 0 (min z.1 z.2)
def meanHi (z : ℝ × ℝ) := translatedMark 0 (max z.1 z.2)

def Sample.meanRaw (X : Sample P) (i j : ℕ) (x : ℝ) :=
  offResponse X.D X.ht.1 X.Q (none,false) (none,true) (X.test [] x) i j
    (X.mark [] false x) (jointTree (X.times [] false x))

def Sample.meanWeights (X : Sample P) := CompactWeights.ofFree X.D.s (freeMeasure X.D)

structure MeanWindow (X : Sample P) (C : ℕ) : Prop where
  sorted : ∀ z, meanLo z ≤ meanHi z
  low : Measurable meanLo
  high : Measurable meanHi
  mass : X.square.real univ ≤ 1
  cross : ∀ q, X.square.real {z | q ∈ Icc (meanLo z) (meanHi z)} ≤ 2*X.L
  variation : ∀ᵐ z ∂X.square,
    (meanLo z ∈ Ioo (0:Level) 1 ∧ meanHi z ∈ Ioo (0:Level) 1) ∧
    |X.meanWeights.left (meanHi z) - X.meanWeights.left (meanLo z)| ≤ 2^C * X.L ∧
    |X.meanWeights.right (meanHi z) - X.meanWeights.right (meanLo z)| ≤ 2^C * X.L ∧
    |(X.Q.levelClock (meanHi z):ℝ) - X.Q.levelClock (meanLo z)| ≤ 2^C * X.L

structure MeanPanel (i j : ℕ) where
  p : Level
  slots : List (Name (JointName 0) × Level)
  comb : CombPanel (none,false) (none,true) p 0 [] slots {i,j}
  arity : slots.length = 4

namespace MeanPanel
variable (B : MeanPanel i j)

def base := historyTree (O := JointName 0) (none,false) (none,true) B.p []
def list := (routes 0 B.slots B.base).filter fun R => decide (OffPair R.tree B.p {i,j})
def atTime (p : Level) (σ : Times) := rootPanelAt 0 B.base (fun _ => p) σ
def valid (R : MeanRoute) (p : Level) (σ : Times) :=
  StrictAt 0 (R.tree.retimeClocks (B.atTime p σ))

def moment (X : Sample P) (R : MeanRoute) (p : Level) (σ : Times) :=
  productMoment X.D X.ht.1 (fun _ => 1) {i,j} (R.tree.retimeClocks (B.atTime p σ))

def term (X : Sample P) (R : MeanRoute) (p : Level) (σ : Times) :=
  if B.valid R p σ then
    panelCoefficient X.D X.Q (none,false) (none,true) {i,j} R (B.atTime p σ) *
      B.moment X R p σ
  else 0

def change (X : Sample P) (R : MeanRoute) (z : ℝ × ℝ) (σ : Times) :=
  B.term X R (meanHi z) σ - B.term X R (meanLo z) σ

def motion (X : Sample P) (R : MeanRoute) (z : ℝ × ℝ) (σ : Times) :=
  if B.valid R (meanLo z) σ ∧ B.valid R (meanHi z) σ then
    B.moment X R (meanHi z) σ - B.moment X R (meanLo z) σ
  else 0

def read (X : Sample P) (R : MeanRoute) (z : ℝ × ℝ) :=
  integrateSlots (freeMeasure X.D) (B.change X R z) R.freeSlots id

end MeanPanel

def meanLevel (R : MeanRoute) (σ : Times) (m : ℕ) :=
  σ (R.tree.sharedLevel (markLeft m) (markRight m))

def meanCharge (X : Sample P) (i j : ℕ) (R : MeanRoute) (σ : Times) :=
  replicaVariance X.D (meanLevel R σ i) + replicaVariance X.D (meanLevel R σ j)

def meanPotential (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) (z q : Level) :=
  (∫ ω, (Moving.forecast hN ht (min q z) z ω)^2 ∂Path.law D) +
    exteriorEnergyClock D hN ht z q

structure MeanEnergy (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ) : Prop where
  mono : ∀ z, Monotone (meanPotential D hN ht z)
  range : ∀ z q, meanPotential D hN ht z q ∈ Icc 0 (replicaVariance D z)
  external : ∀ z a b, z ≤ a → a ≤ b →
    (∫ u, (terminalIncrement D a b u)^2 ∂Path.branchLaw D z) =
      meanPotential D hN ht z b - meanPotential D hN ht z a
  internal : ∀ z a b, a ≤ b → b ≤ z →
    (∫ ω, (Moving.forecastDiff hN ht a b z ω)^2 ∂Path.law D) =
      meanPotential D hN ht z b - meanPotential D hN ht z a

def meanTotal (X : Sample P) (hN : 2 ≤ X.D.N) (i j : ℕ) (R : MeanRoute) (σ : Times)
    (q : Level) :=
  meanPotential X.D hN X.ht.1 (meanLevel R σ i) q +
  meanPotential X.D hN X.ht.1 (meanLevel R σ j) q

structure MeanStamp (X : Sample P) (B : MeanPanel i j) : Prop where
  exactSum : ∀ᵐ z ∂X.square, |Sample.delta (X.meanRaw i j) z| =
    |(B.list.map fun R => B.read X R z).sum|
  raw : Integrable (Sample.delta (X.meanRaw i j)) X.square
  fresh : ∀ R ∈ B.list, ∀ m ∈ ({i,j} : Labels),
    R.tree.sharedLevel (markLeft m) (markRight m) ∈ R.freeSlots
  regular : ∀ R ∈ B.list, ∀ f ∈ ({B.change X R, B.motion X R} : Set _),
    Measurable (Function.uncurry f) ∧ ∃ M : ℝ, ∀ z σ, |f z σ| ≤ M
  payable : ∀ R ∈ B.list, Regular (meanCharge X i j R) ∧
    integrateSlots (freeMeasure X.D) (meanCharge X i j R) R.freeSlots id ≤ 2*defect X.D

def MeanControl (X : Sample P) (B : MeanPanel i j) (R : MeanRoute) (C : ℕ) :=
  ∀ᵐ z ∂X.square, ∀ σ,
    |B.change X R z σ| ≤ 2^C *
      ((if shiftNear R.freeSlots σ (meanLo z) (meanHi z) then meanCharge X i j R σ else 0) +
       X.L * meanCharge X i j R σ + |B.motion X R z σ|)

def MeanWindowStatement : Prop :=
  NormalizeStatement → ∀ (P : Parameters) (g : ℕ), ∃ C, Along P fun X =>
    X.Geo g → X.Charts → X.Square → MeanWindow X C

def MeanPanelStatement : Prop :=
  ∃ K : ℕ, ∀ i j : ℕ, i ≠ j → ∃ B : MeanPanel i j, B.list.length ≤ 2^K

def MeanStampStatement : Prop :=
  NormalizeStatement → ∀ (P : Parameters) (g : ℕ) (X : Sample P),
    X.Geo g → X.Charts → X.Square →
    ∀ i j, i ≠ j → ∀ B : MeanPanel i j, MeanStamp X B

def MeanEnergyStatement : Prop :=
  ∀ (D : Trial) (hN : 2 ≤ D.N) (ht : 0 < D.ρ), MeanEnergy D hN ht

def MeanPhysicalStatement : Prop :=
  ∀ (P : Parameters) (X : Sample P) (hN : 2 ≤ X.D.N),
    MeanEnergy X.D hN X.ht.1 → ∀ i j, i ≠ j → ∀ B : MeanPanel i j, MeanStamp X B →
    ∀ R ∈ B.list, ∀ z σ, meanLo z ≤ meanHi z →
      |B.motion X R z σ| ≤ meanTotal X hN i j R σ (meanHi z) - meanTotal X hN i j R σ (meanLo z)

def MeanCoefficientStatement : Prop :=
  NormalizeStatement → ∀ (P : Parameters) (w : ℕ), ∃ C, ∀ X : Sample P, MeanWindow X w →
    ∀ i j, i ≠ j → ∀ B : MeanPanel i j, MeanStamp X B → ∀ R ∈ B.list, MeanControl X B R C

def MeanSlotsStatement : Prop :=
  NormalizeStatement → ∀ (P : Parameters) (w c : ℕ), ∃ C : ℕ, ∀ X : Sample P,
    X.Square → MeanWindow X w → ∀ i j, i ≠ j → ∀ B : MeanPanel i j, MeanStamp X B →
    ∀ R ∈ B.list, MeanControl X B R c →
    (∀ σ, (∫ z, |B.motion X R z σ| ∂X.square) ≤ 2*X.L * meanCharge X i j R σ) →
      Bill X.square (B.read X R) (2^C * X.L * defect X.D)

def MeanSumStatement : Prop :=
  NormalizeStatement → ∀ (P : Parameters) (g k c : ℕ), ∃ C : ℕ, ∀ X : Sample P,
    X.Geo g → X.Charts → X.Square →
    (∀ i j, i ≠ j → ∃ B : MeanPanel i j, B.list.length ≤ 2^k ∧ MeanStamp X B ∧
      ∀ R ∈ B.list, Bill X.square (B.read X R) (2^c * X.L * defect X.D)) →
    Bill X.square (Sample.delta (X.slot [] 3 false)) (2^C*X.r^3)

def MeanOffStatement : Prop := Uniform fun X C =>
  Bill X.square (Sample.delta (X.slot [] 3 false)) (2^C*X.r^3)

end
end SKSharp.Low
