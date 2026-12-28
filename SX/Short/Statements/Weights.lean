module
public import SX.Short.Statements.Higher
public import SX.Short.Statements.Shell

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

open Heat Heat.Placement Heat.Sites Heat.MarkedNames Heat.Cubic History Cavity
open SKSharp.Path Thermal QuantitativePaper QuantitativeFollowup

namespace ShortCase
variable {s n} (x : ShortCase s n)
abbrev density := upperSlope x.A x.v
end ShortCase

namespace ShortRun
variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z)
variable (f : ShortFrame x) (w : Word)
variable (c : ShortPanel (u.len w) 2) (R : ShortRoute (u.len w))

def depthLoss := 5+(w.length:ℝ)+102*Real.log x.A+12*Real.log ((u.j:ℝ)+1)
def splitMass (y : Level) (z : Z) :=
  if y ∈ u.window w z then (u.δ w.length z)⁻¹ else 0
def BothMass :=
  Integrable (fun z => (u.δ w.length z)⁻¹) u.χ ∧
  (∀ᵐ z ∂u.χ, (freeMeasure x.D).real (u.window w z) / u.δ w.length z ≤ 2*x.density) ∧
  ∀ y, ShortBill u.χ (u.splitMass w y) (3*x.density*u.depthLoss w)

def Weight (o : Option Level) (z : Z) (σ : Times) :=
  o.elim x.density fun t => u.splitMass w (σ t) z
def off (R : ShortRoute (u.len w)) := R ∈ c.rs ∧ OffPair R.tree c.p (Finset.range 2)
def allowed (o : Option Level) := ∀ t ∈ o, t ∈ R.freeSlots
def near (o : Option Level) (j : ℕ) :=
  ¬c.charged R j ∨ R.tree.sharedLevel (mark j false) (mark j true) ∈ o
def rateBase (k : ℕ) :=
  Sides.price w.length k*x.density*u.depthLoss w

def testExp (_u : ShortRun x Z) := if w.length = 0 then (97/32:ℝ) else 4
def pairExp (_u : ShortRun x Z) := if w.length = 0 then (194/65:ℝ) else 8/3
def testSize :=
  if w.length = 0 then (u.Θ/u.S*x.radiusV)^(u.testExp w)*x.A^(1/5:ℝ) else 1
def pairSize := x.radiusV^(u.pairExp w)*x.A^(1/20:ℝ)
def localRate (k : ℕ) :=
  u.rateBase w k*x.v*x.radiusV^2*x.A^(1/5:ℝ)*
    (if w.length = 0 then u.Θ/u.S*x.radiusV else 1)
def otherRate (k : ℕ) :=
  u.rateBase w k*(if w.length = 0 then u.Θ/u.S*(x.star^3+x.r^12/x.star)
    else x.star^2+x.r^12)

def payAt (o : Option Level) (F : Z → Times → ℝ) (B : ℝ) :=
  u.Cost (fun z => integrateSlots (freeMeasure x.D)
    (fun σ => u.Weight w o z σ * F z σ) R.freeSlots id) B

def testOnly (b : Bool) (z : Z) (σ : Times) :=
  if c.legal R (u.upper w b z) σ then
    (c.tree R (u.upper w b z) σ).namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
      (fun y => |u.centered f w z (old y)|^(u.testExp w)) else 0
def powerOnly (b : Bool) (j : ℕ) (z : Z) (σ : Times) :=
  let T := c.tree R (u.upper w b z) σ
  if c.legal R (u.upper w b z) σ then
    T.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
      (fun y => |markedFluctuation x.D j T y|^(u.pairExp w)) else 0
def readPair (b : Bool) (j : ℕ) (z : Z) (σ : Times) :=
  let T := c.tree R (u.upper w b z) σ
  if c.legal R (u.upper w b z) σ then
    T.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
      (fun y => |u.centered f w z (old y)| * (markedFluctuation x.D j T y)^2) else 0

def TestNorm (k : ℕ) :=
  ∀ d T, u.off w d T → ∀ o, u.allowed w T o → ∀ b,
    u.payAt w T o (u.testOnly f w d T b) (u.rateBase w k*x.v*u.testSize w)
def NearNorm (k : ℕ) :=
  ∀ d T, u.off w d T → ∀ o, u.allowed w T o → ∀ j ∈ Finset.range 2,
    u.near w d T o j → ∀ b,
    u.payAt w T o (u.powerOnly f w d T b j) (u.rateBase w k*x.v*u.pairSize w)

def PairCharge (close : Bool) (k : ℕ) :=
  ∀ d T, u.off w d T → ∀ o, u.allowed w T o → ∀ j ∈ Finset.range 2,
    (u.near w d T o j ↔ close = true) → ∀ b,
    u.payAt w T o (u.readPair f w d T b j)
      (if close then u.localRate w k else u.otherRate w k)

def distant (i : Option (Fin (u.len w))) (j e : ℕ) (b : Bool) (z : Z) (σ : Times) :=
  c.cross f R (u.upper w b z) σ i j e
def CrossNorm (k : ℕ) :=
  ∀ d T, u.off w d T → ∀ o, u.allowed w T o → ∀ j ∈ Finset.range 2,
    ¬u.near w d T o j → ∀ b i,
    (∀ e : ℕ, 2 ≤ e → Even e → e ≤ 8*(w.length+3) →
      u.payAt w T o (u.distant f w d T i j e b) (u.rateBase w k*(x.star^2+x.r^12))) ∧
    u.payAt w T o (fun z σ => x.W^2*u.distant f w d T i j 2 b z σ)
      (u.rateBase w k*(x.star^4+x.r^12))

def Coefficient (k : ℕ) :=
  ∀ d T, u.off w d T → ∀ᵐ z ∂u.χ, ∀ σ, u.outside w d T z σ →
    |u.scalar f w d T true z σ-u.scalar f w d T false z σ| ≤
      Sides.price w.length k*x.density*u.δ w.length z
def Changes (k : ℕ) :=
  ∀ d T, u.off w d T →
    let B := Sides.price w.length k*(u.localRate w k+u.otherRate w k)
    u.Cost (u.turn f w d T) B ∧ u.Cost (u.flip f w d T) B
end ShortRun

def shortShellRule : ShortRule := fun u _ w k => u.Shell w k
def shortMassRule : ShortRule := fun u _ w _ => u.BothMass w
def shortTestNorm : ShortRule := fun u f w k => u.TestNorm f w k
def shortNearNorm : ShortRule := fun u f w k => u.NearNorm f w k
def shortCrossNorm : ShortRule := fun u f w k => u.CrossNorm f w k
def shortPairCharge (b : Bool) : ShortRule := fun u f w k => u.PairCharge f w b k
def shortCoefficient : ShortRule := fun u f w k => u.Coefficient f w k
def shortChanges : ShortRule := fun u f w k => u.Changes f w k

def ShortBothMassStatement : Prop :=
  NormalizeStatement → ShortStripProbeStatement → ShortThen shortLocalRule shortMassRule
def shortNormData : ShortRule := shortAnd shortLocalRule (shortAnd shortMassRule shortShellRule)
def ShortTestNormStatement : Prop := ShortThen shortNormData shortTestNorm
def ShortNearNormStatement : Prop := ShortThen shortNormData shortNearNorm
def ShortNearChargeStatement : Prop :=
  ShortThen (shortAnd shortLocalRule (shortAnd shortTestNorm shortNearNorm)) (shortPairCharge true)
def ShortCrossNormStatement : Prop :=
  ShortPruneStatement → ShortThen (shortAnd shortLocalRule (shortAnd shortMassRule shortSupportRule))
    shortCrossNorm
def ShortOtherChargeStatement : Prop :=
  ShortThen (shortAnd (shortAnd shortLocalRule shortMassRule) (shortAnd shortCrossNorm shortSupportRule))
    (shortPairCharge false)
def ShortCoefficientStatement : Prop :=
  NormalizeStatement → ShortPanelCountStatement → ShortThen (shortAnd shortLocalRule shortMassRule)
    shortCoefficient
def ShortChangesStatement : Prop :=
  ShortPanelCountStatement →
    ShortThen (shortAnd (shortAnd shortLocalRule shortCoefficient)
      (shortAnd (shortPairCharge true) (shortPairCharge false))) shortChanges
def ShortChangesPayStatement : Prop := ShortThen shortChanges shortSweepRule

def ShortFractionStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z),
    u.Valid → ∀ (f : ShortFrame x) w k, u.Admissible k w → u.SplitZero f w k → u.ZeroPrice f w k

structure ShortWeightInputs : Prop where
  mass : ShortBothMassStatement
  test : ShortTestNormStatement
  near : ShortNearNormStatement
  localPair : ShortNearChargeStatement
  cross : ShortCrossNormStatement
  other : ShortOtherChargeStatement
  coef : ShortCoefficientStatement
  change : ShortChangesStatement
  pay : ShortChangesPayStatement
  frac : ShortFractionStatement

end
end SKSharp
