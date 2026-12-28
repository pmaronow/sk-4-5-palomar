module
public import SX.Short.Statements.MovingPlacement

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp
noncomputable section

open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

namespace MovingPlacement
variable {s n} {x : ShortCase s n} {f : ShortFrame x} {h : ℕ} (d : MovingProbe f h)

def charge := observedCharge x.D f.ht.1 d.G 0
def A (_ : MovingProbe f h) := keepPair (Sum.inl (none,false) : N h) (.inl (none,true))

def transfer : MovingRule := fun {_} {_} {x} {_} {_} d _ => d.strict →
  ∀ o V, ∃ g : Sample x.D → ℝ, MemLp g 2 (physicalLaw x.D) ∧
    (∫ ω, (g ω)^2 ∂physicalLaw x.D) ≤ d.size^2 ∧ ∀ U, Good d o V U →
    |charge d U - (∫ ω, g ω * centeredSelf x.D (level U) ω ∂physicalLaw x.D)| ≤
      d.size*Real.sqrt (physicalThermalSquare x.D (level U))

def fixed : MovingRule := fun {_} {_} {x} {_} {_} d _ => d.strict →
  ∀ U, Regular d U → level U ∈ range d.v →
    |charge d U - d.pair (level U)| ≤ d.size*Real.sqrt (physicalThermalSquare x.D (level U))

def project (y : Level) := if y ∈ range d.v then d.pair y else 0

def retained (q : Level) :=
  let T := d.spine.pairChart (.inl (none,false)) (.inl (none,true)) (varianceMap x.D q)
  T.run (nativeScalarWeights (imageProfile x.D) x.D.s) 0 (MarkedNames.marks 0)
    (fun U => project d ((trialClockEquiv x.D f.hc).symm (level U)) *
      scalarCovariance (siteScalarBeta x.D) (imageProfile x.D)
        (A d) (keepPair (mark 0 false) (mark 0 true)) U)

def slope (q : Level) : Pay h := fun e P =>
  anchoredExteriorSlope (siteScalarBeta x.D) (imageProfile x.D) (A d)
    (exteriorMarkerMask 0 e) (d.spine.cut 0) e.isSome P (varianceMap x.D q)

def projected (q : Level) : Pay h := fun e P =>
  project d (level (view d e P)) * slope d q e P

def delta (a b : Level) : Pay h := fun e P => slope d b e P - slope d a e P

def change (a b : Level) : Pay h := fun e P =>
  (exteriorPhysicalWeight x.D f.hc f.ht.1 d.G 0 e P - project d (level (view d e P))) *
    delta d a b e P

def deleted : MovingRule := fun d _ =>
  d.strict → ∀ q ∈ Ioo d.t (1:Level), retained d q = 0

def canceled : MovingRule := fun d _ =>
  d.strict → ∀ q ∈ Ioo d.t (1:Level), outside d (projected d q) = 0

def priced : MovingRule := fun {_} {_} {x} {_} {h} d k =>
  d.strict → ∀ a ∈ Ioo d.t (1:Level), ∀ b ∈ Ico a (1:Level),
  (∀ e, ok (delta d a b e)) ∧
  (∀ e P, |delta d a b e P| ≤ Sides.price h k*((varianceMap x.D b:ℝ)-varianceMap x.D a)) ∧
  live d (change d a b) ∧ ∀ e P, Regular d (view d e P) →
    change d a b e P = (charge d (view d e P) - project d (level (view d e P))) * delta d a b e P

def balance : MovingRule := fun d _ =>
  d.strict → ∀ a ∈ Ioo d.t (1:Level), ∀ b ∈ Ico a (1:Level),
  d.exterior b - d.exterior a = outside d (change d a b)

def Payment (k : ℕ) (c : Grid h) :=
  ∀ a ∈ Ioo d.t (1:Level), ∀ b ∈ Ico a (1:Level),
  ∀ i, let Y := fun r y : Level => c.a i (r,y) * change d a b (c.e i) (c.slot x.D i r y)
       let J := fun r => ∫ y, Y r y ∂rho x.D (c.fresh i)
       Integrable J (marks x.D) ∧
       ∀ᵐ r ∂marks x.D, |J r| ≤ d.price k*((varianceMap x.D b:ℝ)-varianceMap x.D a)*d.arm

def slices : MovingRule := fun d k => d.strict → ∃ c, Grid.Covers d c k ∧ Payment d k c

def MovingTransferStatement : Prop := MovingUniform transfer
def MovingFixedStatement : Prop := MovingUniform fixed
def MovingDeleteStatement : Prop := MovingUniform deleted
def MovingCancelStatement : Prop := MovingAfter deleted canceled
def MovingPayoffStatement : Prop := MovingUniform priced
def MovingBalanceStatement : Prop := MovingAfter (movingBoth priced canceled) balance
def MovingSlicesStatement : Prop :=
  MovingAfter (movingBoth (movingBoth transfer fixed)
    (movingBoth movingPinData (movingBoth anchored priced))) slices
def MovingExteriorStatement : Prop :=
  MovingAfter (movingBoth (movingBoth balance priced) slices) movingExteriorPrice

end MovingPlacement

end
end SKSharp
