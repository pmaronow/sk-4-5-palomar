module
public import SX.Long.Statements.Common
public import ShortThermalPairing
public import UShortUnaryPin
public import EnergyRoughThermal

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set SKUpper
open scoped ENNReal NNReal

namespace SKSharp.Long
noncomputable section
open UpperFlank

def depth (n : ℕ) : ℕ := ⌈30 * logSize n⌉₊
def mass (D : Trial) := clockMass D.N D.β D.ρ

structure Budget (D : Trial) (i : ℕ) (t : ℝ) : Prop where
  moment : MomentTrial D
  atom : ∀ q, freeMeasure D {q} = 0
  large : 64 ≤ t
  v : 0 < bandValue D.s i ∧ bandValue D.s i ≤ 1
  pos : 0 < mass D
  count : (depth D.N : ℝ) ≤ t
  mesh : 2 * mass D ≤ (2:ℝ)^depth D.N
  logFloor : -Real.log D.s ≤ t
  thermal : (∫ q in {q : Level | bandValue D.s i ≤ cdf D q}, longitudinal D q ∂freeMeasure D)
    ≤ t^2/(mass D * bandValue D.s i)
  point : ∀ q ∈ freeSupport D, longitudinal D q ≤ t^2/(mass D * cdf D q^2)

def BudgetStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C k : ℝ, 1 ≤ C ∧ 0 ≤ k ∧ ∀ᶠ n : ℕ in atTop,
    ∀ D : Trial, D.N = n → D.β = β → D.s = scheduledFloor D.N β →
    MomentTrial D → VarianceClockGeometry D → VarianceClockMassTransport D →
    ∀ i : ℕ, bandValue D.s i ≤ 1 → ∀ t : ℝ, C*logSize n^k ≤ t → Budget D i t

structure ListLaw (D : Trial) (i : ℕ) (χ : Measure LongList) : Prop where
  finite : IsFiniteMeasure χ
  small : χ.real univ ≤ bandValue D.s i
  fst : χ.map Prod.fst ≤ (freeMeasure D).restrict (cdfBand D i)
  snd : χ.map Prod.snd ≤ (freeMeasure D).restrict (cdfBand D i)
  order : ∀ᵐ z ∂χ, z.2 ≤ z.1

structure Test (L : ℝ) (f : LongTest) : Prop where
  pos : 0 ≤ L
  meas : Measurable (fun u : LongList × ℝ × ℝ => f u.1 u.2.1 u.2.2)
  anchor : ∀ z, f z 0 0 = 0
  lip : ∀ z x y x' y', |f z x y - f z x' y'| ≤ L*(|x-x'|+|y-y'|)

abbrev When := Option (LongList → Level)
def Allowed (w : When) : Prop :=
  w = none ∨ w = some Prod.fst ∨ w = some Prod.snd ∨ (∃ t, w = some (fun _ => t))

abbrev Field (D : Trial) := LongList → Path.Point D → ℝ
def average {D : Trial} (χ : Measure LongList) (P : Field D) (ω : Path.Point D) := ∫ z, P z ω ∂χ
def Sq (D : Trial) (X : Path.Point D → ℝ) (b : ℝ) : Prop :=
  Integrable (fun ω => X ω ^ 2) (Path.law D) ∧ (∫ ω, X ω ^ 2 ∂Path.law D) ≤ b
def rate (D : Trial) (i : ℕ) (χ : Measure LongList) (L : ℝ) :=
  L^2 * χ.real univ / (mass D * bandValue D.s i)

def Bounded (D : Trial) (χ : Measure LongList) (L : ℝ) (P : Field D) : Prop :=
  Measurable (Function.uncurry P) ∧ Integrable (Function.uncurry P) (χ.prod (Path.law D)) ∧
    ∀ᵐ z ∂χ, ∀ᵐ ω ∂Path.law D, |P z ω| ≤ 4*L

def Local (P : (D : Trial) → ℕ → ℝ → Measure LongList → ℝ → LongTest → Prop) : Prop :=
  ∀ (D : Trial) (i : ℕ) (t : ℝ), Budget D i t → ∀ χ, ListLaw D i χ →
    ∀ L f, Test L f → P D i t χ L f

def RawStatement : Prop :=
  Local fun D i t χ L f => Bounded D χ L (longCenteredTest D f) ∧
    Sq D (average χ (longCenteredTest D f)) (t^4 * rate D i χ L)

def Projected (D : Trial) (i : ℕ) (t : ℝ) (χ : Measure LongList) (L : ℝ)
    (f : LongTest) (w : When) : Prop :=
  (∃ P, LongVersion D χ f w P) ∧
    ∀ P, LongVersion D χ f w P → Bounded D χ L P ∧
      Sq D (average χ P) (t^8 * rate D i χ L)

def ProjectionStatement : Prop :=
  Local fun D i t χ L f => ∀ w, Allowed w → Projected D i t χ L f w

end
end SKSharp.Long
