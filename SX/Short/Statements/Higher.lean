module
public import SX.Short.Statements.Budget

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

open Heat Heat.Placement Heat.Sites Heat.MarkedNames Heat.Cubic History Cavity
open SKSharp.Path Thermal QuantitativePaper QuantitativeFollowup

def shortSupportRule : ShortRule := fun {_s _n x Z} [_] _ _ _ k => x.Support Z k

namespace ShortCase
variable {s n} (x : ShortCase s n)
abbrev newClip := x.r^(3/100:ℝ)
abbrev oldClip := x.r^(-(1/200:ℝ))
abbrev reach := x.r^(199/200:ℝ)
end ShortCase

namespace ShortRun
variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z)
variable (f : ShortFrame x) (w : Word) {a : ℕ}
variable (c : ShortPanel (u.len w) a) (R : ShortRoute (u.len w))

def HighPanel (k : ℕ) :=
  ∀ a ∈ Finset.Icc 3 4, ∀ d : ShortPanel (u.len w) a, ∀ T, d.mixed T →
  ∀ b, u.Cost (fun z => d.term f T (u.upper w b z) (u.centered f w z))
    (Sides.price w.length k*(x.W^3+x.W*(x.star^2+x.r^12)))

def charge (b : Bool) (i j : ℕ) (z : Z) (σ : Times) :=
  let t := u.upper w b z
  let T := c.tree R t σ
  if c.legal R t σ then T.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
    (fun y => |u.centered f w z (old y)| * |markedFluctuation x.D i T y| *
      (markedFluctuation x.D j T y)^2) else 0

def Young (k : ℕ) (fresh : Bool) :=
  ∀ a ∈ Finset.Icc 3 4, ∀ d : ShortPanel (u.len w) a, ∀ T, d.mixed T →
  ∀ i ∈ Finset.range a, ¬d.charged T i → ∀ j ∈ Finset.range a, i ≠ j →
  (d.charged T j ↔ fresh = true) → ∀ b,
    u.Cost (fun z => integrateSlots (freeMeasure x.D) (u.charge f w d T b i j z) T.freeSlots id)
      (Sides.price w.length k*(if fresh then x.W*(x.star^2+x.r^12) else x.W^3))

def CrossPrice (k : ℕ) :=
  ∀ a ∈ Finset.Icc 3 4, ∀ d : ShortPanel (u.len w) a, ∀ T, d.mixed T →
  ∀ j, d.charged T j → ∀ b, ∀ e, 2 ≤ e → Even e → e ≤ 8*(w.length+3) →
  let pay := fun F : Z → Times → ℝ =>
    u.Cost (fun z => integrateSlots (freeMeasure x.D) (F z) T.freeSlots id)
      (Sides.price w.length k*(x.star^2+x.r^12))
  (∀ i, pay (fun z σ => d.cross f T (u.upper w b z) σ i j e)) ∧
    ∀ i ∈ Finset.range a, ¬d.charged T i →
      pay (fun z σ => d.taggedCross f T (u.upper w b z) σ i j e)

def high (a : ℕ) (b : Bool) (z : Z) :=
  u.entry f w b z (if a = 3 then 6 else 7) - u.fresh f w b z a
def Prescribed (k : ℕ) :=
  ∀ a ∈ Finset.Icc 3 4, ∀ b, u.Cost (u.high f w a b) (u.rate w k 10)

def screened (z : Z) : JointTest (u.len w) x.D.N :=
  fun y => SKUpper.clip x.oldClip (u.centered f w z y)
def boundedFresh (a : ℕ) (b : Bool) (z : Z) :=
  shortClippedFresh x.D f.ht.1 f.Q (u.upper w b z) (u.screened f w z) a x.newClip

def Occupied :=
  (∀ᵐ z ∂u.χ, shortFreshWindow (u.upper w false z) (u.p w.length true z)
    (u.q z) (u.p w.length true z)) ∧
  ∀ p, u.χ.real {z | p ∈ Icc (u.q z) (u.p w.length true z)} ≤ 2*x.reach

def HighTail (k : ℕ) :=
  (∀ b, ∀ᵐ z ∂u.χ, jointExpect x.D f.ht.1 (jointTree (u.upper w b z))
    (fun y => |u.centered f w z y|^4000) ≤ Sides.price w.length k) ∧
  ∀ᵐ t ∂freeMeasure x.D, (replicaLaw x.D t).real
    {z | x.newClip < |centeredOverlap x.D t z|} ≤ x.r^20

def ScreenCost (k : ℕ) :=
  ∀ a ∈ Finset.Icc 3 4, ∀ b, u.Cost (fun z => u.fresh f w b z a - u.boundedFresh f w a b z)
    (Sides.price w.length k*x.r^8)

def Variation (k : ℕ) :=
  ∀ a ∈ Finset.Icc 3 4, u.Cost (u.boundedFresh f w a true - u.boundedFresh f w a false)
    (Sides.price w.length k*x.oldClip*x.newClip^(a-2)*(2*x.reach)*shortFreeVariance x.D)

def FreshDiff (k : ℕ) :=
  ∀ a ∈ Finset.Icc 3 4, u.Cost (fun z => u.fresh f w true z a - u.fresh f w false z a)
    (u.rate w k 10)
end ShortRun

def shortCrossRule : ShortRule := fun u f w k => u.CrossPrice f w k
def shortYoungRule (b : Bool) : ShortRule := fun u f w k => u.Young f w k b
def shortHighPanelRule : ShortRule := fun u f w k => u.HighPanel f w k
def shortHighRule : ShortRule := fun u f w k => u.Prescribed f w k
def shortOccupationRule : ShortRule := fun u _ w _ => u.Occupied w
def shortTailsRule : ShortRule := fun u f w k => u.HighTail f w k
def shortScreenRule : ShortRule := fun u f w k => u.ScreenCost f w k
def shortVariationRule : ShortRule := fun u f w k => u.Variation f w k
def shortFreshRule : ShortRule := fun u f w k => u.FreshDiff f w k

def ShortCrossPriceStatement : Prop :=
  ShortPruneStatement → ShortThen (shortAnd shortLocalRule shortSupportRule) shortCrossRule
def ShortLocalYoungStatement : Prop := ShortThen shortLocalRule (shortYoungRule false)
def ShortFarYoungStatement : Prop :=
  ShortThen (shortAnd shortLocalRule shortCrossRule) (shortYoungRule true)
def ShortHighPanelStatement : Prop :=
  ShortPanelCountStatement → ShortThen
    (shortAnd shortLocalRule (shortAnd (shortYoungRule false) (shortYoungRule true))) shortHighPanelRule
def ShortHighSumStatement : Prop :=
  ShortPanelExistStatement → ShortPanelLabelsStatement → ShortPanelTraceStatement →
  ShortPanelCountStatement → ShortThen (shortAnd shortLocalRule shortHighPanelRule) shortHighRule

def ShortOccupationStatement : Prop := ShortThen shortLocalRule shortOccupationRule
def ShortHighTailStatement : Prop := ShortThen shortLocalRule shortTailsRule
def ShortScreenStatement : Prop :=
  ShortPanelCountStatement → ShortPanelExistStatement → ShortPanelLabelsStatement →
  ShortThen (shortAnd shortLocalRule shortTailsRule) shortScreenRule
def ShortVariationStatement : Prop :=
  NormalizeStatement → ShortFreshVariationStatement →
    ShortThen (shortAnd shortLocalRule shortOccupationRule) shortVariationRule
def ShortFreshPayStatement : Prop :=
  ShortThen (shortAnd shortSupportRule (shortAnd shortScreenRule shortVariationRule)) shortFreshRule
def ShortHighPayStatement : Prop :=
  ShortThen (shortAnd (shortAnd shortHighRule shortFreshRule) (shortAnd shortFixRule shortRestRule))
    (fun u f w k => ∀ b, u.Cost (u.cubic f w b) (u.unscaled k w.length))

structure ShortHigherInputs : Prop where
  cross : ShortCrossPriceStatement
  near : ShortLocalYoungStatement
  far : ShortFarYoungStatement
  panel : ShortHighPanelStatement
  total : ShortHighSumStatement
  occupied : ShortOccupationStatement
  tail : ShortHighTailStatement
  screen : ShortScreenStatement
  change : ShortVariationStatement
  add : ShortFreshPayStatement
  pay : ShortHighPayStatement

end
end SKSharp
