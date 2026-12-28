module
public import SX.Short.Statements.ShiftDirection
public import MovingList
public import UQExteriorClock
public import EnergyThermalUpperApply

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

open History SKSharp.Path Thermal
open scoped InnerProductSpace

namespace ShortCase
variable {s n} (x : ShortCase s n)

abbrev future := (freeMeasure x.D).restrict {q : Level | x.v ≤ cdf x.D q}

def rankCost (k : ℕ) : Prop :=
  Integrable (Moving.scoreRate x.D) x.future ∧
    (∫ q, Moving.scoreRate x.D q ∂x.future) ≤ k*x.A^3/x.M

def anchor (q y : Level) (ω : Point x.D) :=
  read x.D y (fun t => partner x.D (max q y) t ^ 2) ω

def Anchor (k : ℕ) (q : Level) (B : Level → ℝ) : Prop :=
  (∀ᵐ p ∂x.η₀, q ≤ p) ∧ Integrable B (freeMeasure x.D) ∧
  (∫ y, B y ∂freeMeasure x.D) ≤ k*x.A^10/x.M ∧
  ∀ᵐ y ∂freeMeasure x.D, Delay.Mark (law x.D) (x.anchor q y) 16 ∧
    (∫ ω, x.anchor q y ω ∂law x.D) ≤ B y

end ShortCase

namespace ShortRun
variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
variable (u : ShortRun x Z) (f : ShortFrame x) (w : Word)

abbrev side := u.avg f w false
abbrev lo := u.p w.length false
abbrev hi := u.p w.length true

def SideDom (k : ℕ) :=
  ∀ᵐ z ∂u.χ,
    StronglyMeasurable[Path.past x.D (u.lo w z)] (u.side f w z) ∧
    MemLp (u.side f w z) ⊤ (law x.D) ∧ (0 ≤ᵐ[law x.D] u.side f w z) ∧
    ∀ᵐ ω ∂law x.D, (u.side f w z ω)^2 ≤ Sides.price w.length k *
      (1 + ∑ i, sidePair x.D (u.past w z i) x.W (2*(w.length+2)) ω)

def Weighted (k : ℕ) :=
  Moving.Weight (law x.D) u.χ (u.side f w) (Sides.price w.length k)
    (Sides.price w.length k*x.r^12) ∧
  ∀ᵐ z ∂u.χ, StronglyMeasurable[Path.past x.D (u.lo w z)] (u.side f w z)

def early (y : Level) (z : Z) :=
  if y ≤ u.lo w z then
    ∫ ω, u.side f w z ω * read x.D y
      (fun t => terminalIncrement x.D (u.lo w z) (u.hi w z) t ^ 2) ω ∂law x.D
  else 0

def Anchored : Prop :=
  ∀ q, (∀ᵐ p ∂x.η₀, q ≤ p) →
    ∀ y : Level, ∀ᵐ z ∂u.χ, 0 ≤ u.early f w y z ∧
      u.early f w y z ≤ ∫ ω, u.side f w z ω * x.anchor q y ω ∂law x.D

def Earlier (k : ℕ) :=
  ∃ B : Level → ℝ, Integrable B (freeMeasure x.D) ∧
    (∫ y, B y ∂freeMeasure x.D) ≤ u.rayPrice w k ∧
    ∀ᵐ y ∂freeMeasure x.D, Moving.Majorant u.χ (u.early f w y) (B y)

abbrev upperClock := placementClock x.D f.hc x.geometry.2.2.1
abbrev forecast (z : Z) := Moving.forecastDiff
  (show 2 ≤ x.D.N by rw [f.size]; have := f.hm; omega) f.ht.1 (u.lo w z) (u.hi w z)

def late (l r : Level) (z : Z) :=
  let G := Moving.total x.future (upperClock f) (u.forecast f w z)
  ∫ ω, u.side f w z ω * (G l r ω ^ 2 + G (u.hi w z) r ω ^ 2) ∂law x.D

def Later (k : ℕ) :=
  ∀ l r, Moving.Majorant u.χ (u.late f w l r) (u.rayPrice w k)
end ShortRun

def shortShiftDom : ShortRule := fun u f w k => u.SideDom f w k
def shortShiftWeight : ShortRule := fun u f w k => u.Weighted f w k
def shortShiftAnchor : ShortRule := fun u f w _ => u.Anchored f w
def shortShiftBefore : ShortRule := fun u f w k => u.Earlier f w k
def shortShiftAfter : ShortRule := fun u f w k => u.Later f w k

def ShortShiftRankStatement : Prop := ShortFrequently (fun x _ k => x.rankCost k)
def ShortShiftCutStatement : Prop := ShortFrequently (fun x _ k => ∃ q B, x.Anchor k q B)
def ShortShiftDomStatement : Prop := ShortThen shortLocalRule shortShiftDom
def ShortShiftWeightStatement : Prop :=
  ShortDefectStatement → ShortDelayStatement →
    ShortThen (shortAnd shortLocalRule shortShiftDom) shortShiftWeight
def ShortShiftAnchorStatement : Prop :=
  ShortThen (shortAnd shortLocalRule shortShiftWeight) shortShiftAnchor
def ShortShiftBeforeStatement : Prop :=
  ShortShiftCutStatement →
    ShortThen (shortAnd shortShiftWeight shortShiftAnchor) shortShiftBefore
def ShortShiftAfterStatement : Prop :=
  ShortShiftRankStatement →
    ShortThen (shortAnd shortLocalRule shortShiftWeight) shortShiftAfter

def shortShiftPrices : ShortRule := shortAnd (shortAnd shortLocalRule shortShiftOld)
  (shortAnd shortShiftBefore shortShiftAfter)

end
end SKSharp
