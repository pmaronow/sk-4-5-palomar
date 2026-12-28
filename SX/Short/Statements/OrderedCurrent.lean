module
public import SX.Short.Statements.OrderedBase
public import ShortMixedLaterAverage
public import EnergyMixedEarlierPrice

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

open SKSharp.Path
namespace ShortOrderedData
variable {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)

structure Local (k : ℕ) (q p : Level) : Prop where
  strict : (![q],p) ∈ jointDomain d.D 1 (· < ·)
  mid : d.u k ≤ (q:ℝ) ∧ d.u k ≤ cdf d.D ((q:ℝ)/2)
  rank : d.x.v ≤ cdf d.D q
  cap : cdf d.D p+(varianceMap d.D p:ℝ) ≤ 2*k*d.x.v
  curvature : |rightCurvature d.D (varianceMap d.D p)| ≤ 4*d.x.b₀

abbrev Label := JointName 1 ⊕ Bool
abbrev e := jointInclusion (JointName 1)
abbrev a := e (none,false)
abbrev b := e (none,true)
abbrev past (q : Level) := jointPast (![q])
abbrev chosen := Finset.univ.filter (fun s : JointName 1 => s.1.isSome)

structure Mix where
  i : ℕ
  j : ℕ
  neq : i ≠ j
  aug : Bool
  q : Level
  p : Level
  frame : RightFrame (Name Label) (marks i ++ marks j)
  eq : ∀ r, frame.treeAt r = combTree (.inl a) (.inl b) r
    (if aug then jointAugment (past q) p else renameObservations (renameObserved e) (past q))

namespace Mix
abbrev start (m : Mix) := Function.update m.frame.clocks m.frame.vertex m.p
abbrev panels (m : Mix) := routes m.frame.entrance m.frame.slots m.frame.tree
abbrev slot (m : Mix) (R : Route (Name Label)) := R.tree.sharedLevel (mark m.i false) (mark m.i true)
def fixed (m : Mix) (R : Route (Name Label)) (σ : Times) : Prop :=
  ∀ z, z ∉ R.freeSlots → σ z = m.start z
end Mix

abbrev Mtest (m : Mix) := fun w : Label → Configuration d.D.N =>
  shortTieClip d.D d.H m.q (w ∘ e)
def Mrow (m : Mix) (U : CompactTree (Name Label)) :=
  let G := d.Mtest m
  let A := if m.aug then augmentedMixedTest d.D G m.p (.inr false) (.inr true) else G
  let I : Labels := if m.aug then {m.i} else {m.i,m.j}
  mixedRowCharge d.D d.f.ht.1 A a b m.i m.j I U -
    mixedProjectedCharge d.D d.f.ht.1 G m.p a b m.i m.j (projectedNames e chosen m.i) U

def charge (m : Mix) (R : Route (Name Label)) (σ : Times) :=
  clockGateProduct (hardClockGate m.frame.vertex) (mixedSplitGates m.i m.j) R.tree *
    R.panel (.ofFree d.D.s d.ν) (d.Mrow m) σ

abbrev slotSum (m : Mix) (R : Route (Name Label)) :=
  integrateSlots d.ν (d.charge m R) R.freeSlots m.start
abbrev mixRaw (m : Mix) := (m.panels.map (d.slotSum m)).sum

abbrev lateNorm (g : Level → ℝ) (p : Level) :=
  Real.sqrt (∫ ω, (∫ z in Ioi p, g z * Moving.fluctuation d.D z ω ∂d.ν)^2 ∂law d.D)
def Forecast (k : ℕ) : Prop :=
  ∀ p : Level, d.x.v ≤ cdf d.D p → ∀ g : Level → ℝ, Measurable g → (∀ z, |g z| ≤ 1) →
    (∀ ω, IntegrableOn (fun z => g z * Moving.fluctuation d.D z ω) (Ioi p) d.ν) ∧
    Integrable (fun ω => (∫ z in Ioi p, g z * Moving.fluctuation d.D z ω ∂d.ν)^2) (law d.D) ∧
    d.lateNorm g p ≤ 10*d.J k

abbrev mCap (k : ℕ) (q p : Level) :=
  d.H*(d.x.v*(d.T q + d.T p) + Real.sqrt (d.T p)*d.J k)

def FixedMix (k : ℕ) : Prop :=
  ∀ m : Mix, d.Local k m.q m.p → ∀ R ∈ m.panels, m.slot R ∉ R.freeSlots →
    ∀ σ, m.fixed R σ → |d.charge m R σ| ≤ (k:ℝ)^2*d.H*d.x.v*(d.T m.q + d.T m.p)

def EarlyMix (k : ℕ) : Prop :=
  ∀ m : Mix, d.Local k m.q m.p → ∀ R ∈ m.panels, m.slot R ∈ R.freeSlots →
    ∀ σ, m.fixed R σ → ∀ᵐ t ∂d.ν.restrict (Iio m.p),
      |d.charge m R (Function.update σ (m.slot R) t)| ≤
        k*d.H*Real.sqrt (d.T m.p)*Real.sqrt (earlierSquareEnvelope d.D (d.u k) t)

def LateMix (k : ℕ) : Prop :=
  ∀ m : Mix, d.Local k m.q m.p → ∀ R ∈ m.panels, m.slot R ∈ R.freeSlots →
    ∀ σ, m.fixed R σ →
      let F := fun t => d.charge m R (Function.update σ (m.slot R) t)
      Integrable F d.ν ∧ ∃ g : Level → ℝ, Measurable g ∧ (∀ t, |g t| ≤ 1) ∧
        |∫ t in Ioi m.p, F t ∂d.ν| ≤
          k*d.H*Real.sqrt (d.T m.p)*(d.J k + d.lateNorm g m.p)

def MixedPoint (k : ℕ) : Prop :=
  ∀ q p, d.Local k q p →
    |shortTieError d.D d.f.T 1 ((![q],p),shortTieClip d.D d.H q)| ≤
      (k:ℝ)^12*d.mCap k q p

def TwoPoint (k : ℕ) : Prop :=
  ∀ q p, d.Local k q p →
    |d.f.T.terms 1 ((![q],p),shortTieClip d.D d.H q) 5| ≤
      (k:ℝ)^4*d.H*(d.x.b₀*d.V p + d.x.v*d.T p)

def Current (k : ℕ) : Prop :=
  ∀ b, AEStronglyMeasurable (d.gate b) d.χ ∧ AEStronglyMeasurable (d.R 5 b) d.χ ∧
    ∀ᵐ z ∂d.χ,
      let p := shortOrderedEnd b z
      |d.gate b z| ≤ (k:ℝ)^12*d.mCap k z.2 p ∧
      |d.R 5 b z| ≤ (k:ℝ)^4*d.H*(d.x.b₀*d.V p + d.x.v*d.T p)
end ShortOrderedData

open ShortOrderedData

def ShortOrderedForecastStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Forecast k

def ShortOrderedFixedMixStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.FixedMix k)

def ShortOrderedEarlyMixStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.EarlyMix k)

def ShortOrderedLateMixStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.LateMix k)

def ShortOrderedSlotSumStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Forecast k → d.FixedMix k →
    d.EarlyMix k → d.LateMix k → ∀ m : Mix, d.Local k m.q m.p →
    ∀ R ∈ m.panels, |d.slotSum m R| ≤ (k:ℝ)^3*d.mCap k m.q m.p

def ShortOrderedOrdersStatement : Prop :=
  NormalizeStatement → MoveStatement →
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k →
    (∀ m : Mix, d.Local k m.q m.p → ∀ R ∈ m.panels,
      |d.slotSum m R| ≤ (k:ℝ)^3*d.mCap k m.q m.p) → d.MixedPoint k

def ShortOrderedParityStatement : Prop :=
  SeedParityStatement → ShortOrderedAlong (fun d k => d.Good k → d.TwoPoint k)

def ShortOrderedDiagonalStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.MixedPoint k → d.TwoPoint k → d.Current k

def ShortOrderedCurrentPayStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Current k →
    d.Ends d.gate k ∧ d.Ends (d.R 5) k

def ShortOrderedCurrentStatement : Prop :=
  NormalizeStatement → MoveStatement → JointErrorsStatement →
    ShortOrderedAlong (fun d k => d.Good k → d.Ends d.gate k ∧ d.Ends (d.R 5) k)

end
end SKSharp
