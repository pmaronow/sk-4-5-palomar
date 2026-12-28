module
public import SX.Short.Statements.OrderedFresh

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

namespace ShortOrderedData
variable {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)

abbrev taylor (a : ℕ) := d.R (if a = 3 then 6 else 7)
def freshTerm (a : ℕ) (b : Bool) (z : ShortOrderedZ) :=
  shortFreshTerm d.D d.f.ht.1 d.Q (time b z) (d.G z) a

def table (c : ShortOrderedChart a) (onlyFresh b : Bool) (z : ShortOrderedZ) :=
  (d.Q.alpha/2)^a / (a.factorial:ℝ) * (c.panels.map fun R =>
    if shortOrderedLive R (Finset.range a) ∧
      (onlyFresh → ShortOrderedChart.fresh R (Finset.range a))
    then d.panel c R (Finset.range a) (shortOrderedEnd b) z else 0).sum

def Traces (onlyFresh : Bool) : Prop :=
  ∀ a ∈ Finset.Icc 3 4, ∀ (c : ShortOrderedChart a) b,
    (if onlyFresh then d.freshTerm a b else d.taylor a b) =ᵐ[d.χ] d.table c onlyFresh b

def TaylorCost (k : ℕ) : Prop :=
  ∀ a ∈ Finset.Icc 3 4,
    d.Cost (shortOrderedDiff (d.freshTerm a)) ((k:ℝ)^12*d.err k a) ∧
    ∀ b, d.Cost (fun z => d.taylor a b z - d.freshTerm a b z) ((d.W k)^25*d.H/d.x.M)

def Sites (k : ℕ) : Prop :=
  ∀ b, ∀ᵐ z ∂d.χ,
    let F := (shortGrowthViews d.D d.f.ht.1 (time b z) d.f.m 1 true false
      d.H d.x.W ((ell d.D.N)^32)).2.1
    ShortGrowthCutAt d.D d.f.hm d.f.size d.f.ht d.f.hc
      (time b z) (fun w => d.G z w / d.H) F k

def Scaled : Prop :=
  ∀ b, ∀ᵐ z ∂d.χ,
    let G := fun w => d.G z w / d.H
    d.X b z = d.H * jointExpect d.D d.f.ht.1 (jointTree (time b z))
      (timesOverlap G (none,false) (none,true)) ∧
    ∀ i, d.R i b z = d.H * d.f.T.terms 1 (time b z,G) i
end ShortOrderedData

def ShortOrderedHighTraceStatement : Prop :=
  NormalizeStatement →
    ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Traces false

def ShortOrderedFreshTraceStatement : Prop :=
  NormalizeStatement →
    ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Traces true

def ShortOrderedTaylorSumStatement : Prop :=
  NormalizeStatement → ShortOrderedChartsStatement → ShortOrderedAlong (fun d k =>
    d.Good k → d.Panels k → d.Traces false → d.Traces true →
      d.Prescribed k → d.FreshCost k → d.TaylorCost k)

def ShortOrderedHighPayStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.TaylorCost k → d.Pay (shortOrderedDiff d.high) k)

def ShortOrderedSitesStatement : Prop :=
  ShortGrowthStatement → ExpandStatement → JointErrorsStatement →
    ShortOrderedAlong (fun d k => d.Good k → d.Sites k)

def ShortOrderedScaledStatement : Prop :=
  NormalizeStatement → ExpandStatement →
    ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Scaled

def ShortOrderedRestoreStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.Sites k → d.Scaled → d.Ends d.rest k)

def ShortOrderedCorrectionStatement : Prop :=
  NormalizeStatement → ShortOrderedAlong (fun d k => d.Good k → d.Ends d.correction k)

def ShortOrderedHighStatement : Prop :=
  NormalizeStatement → ShortGrowthStatement → ExpandStatement → JointErrorsStatement →
    ShortOrderedAlong (fun d k => d.Good k → d.Panels k → d.Scalar k →
      d.Pay (shortOrderedDiff d.high) k ∧ d.Ends d.rest k ∧ d.Ends d.correction k)

end
end SKSharp
