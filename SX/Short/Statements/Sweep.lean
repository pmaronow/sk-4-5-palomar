module
public import SX.Short.Statements.Panel

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

open QuantitativePaper QuantitativeFollowup Heat Heat.Placement Heat.Sites Heat.MarkedNames
open Heat.CompactShape Heat.Cubic Heat.Spine History Cavity SKSharp.Path Thermal

namespace ShortRun
variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
variable (u : ShortRun x Z) (f : ShortFrame x) (w : Word)
variable (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w))

abbrev window (z : Z) := Icc (u.p w.length false z) (u.p w.length true z)
def hit (z : Z) (σ : Times) := ∃ r ∈ R.freeSlots, σ r ∈ u.window w z
def outside (z : Z) (σ : Times) := ¬u.hit w R z σ ∧ ∀ b, c.legal R (u.upper w b z) σ
abbrev scalar (b : Bool) (z : Z) (σ : Times) := c.coeff f R (u.upper w b z) σ
abbrev physical (b : Bool) (z : Z) (σ : Times) :=
  c.phys f R (u.upper w b z) (u.centered f w z) σ

def frozen (z : Z) (σ : Times) :=
  if u.outside w c R z σ then u.scalar f w c R true z σ *
    (u.physical f w c R true z σ - u.physical f w c R false z σ) else 0
def slopePart (z : Z) (σ : Times) :=
  if u.outside w c R z σ then (u.scalar f w c R true z σ - u.scalar f w c R false z σ) *
    u.physical f w c R false z σ / u.δ w.length z else 0
def swept (z : Z) (σ : Times) :=
  if u.hit w R z σ then (u.scalar f w c R true z σ * u.physical f w c R true z σ -
    u.scalar f w c R false z σ * u.physical f w c R false z σ) / u.δ w.length z else 0

def hold (z : Z) := integrateSlots (freeMeasure x.D) (u.frozen f w c R z) R.freeSlots id
def turn (z : Z) := integrateSlots (freeMeasure x.D) (u.slopePart f w c R z) R.freeSlots id
def flip (z : Z) := integrateSlots (freeMeasure x.D) (u.swept f w c R z) R.freeSlots id

def sweepRate (k : ℕ) :=
  let B := Sides.price w.length k * shortPolynomial u.j
  if w.length = 0 then B*u.Θ*x.r^3*x.A^(-(1/10:ℝ))/u.S else B*x.r^2*x.A^100
def Sweep (k : ℕ) :=
  ∀ (d : ShortPanel (u.len w) 2) (T : ShortRoute (u.len w)), T ∈ d.rs →
    OffPair T.tree d.p (Finset.range 2) →
    u.Cost (u.turn f w d T) (u.sweepRate w k) ∧ u.Cost (u.flip f w d T) (u.sweepRate w k)
def SplitZero (k : ℕ) :=
  ∃ E L : Z → ℝ, (∀ᵐ z ∂u.χ, u.zeroDiff f w z = E z + u.δ w.length z * L z) ∧
    u.Cost E (u.unscaled k w.length/2) ∧ u.Cost L (u.scaled k w.length/2)
end ShortRun

def shortSweepRule : ShortRule := fun u f w k => u.Sweep f w k
def shortSplitRule : ShortRule := fun u f w k => u.SplitZero f w k

def ShortSweepStatement : Prop := ShortInputs → ShortAlong shortSweepRule
def ShortHoldStatement : Prop := ShortInputs → ShortAlong shortSplitRule

end
end SKSharp
