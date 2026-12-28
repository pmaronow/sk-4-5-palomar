module
public import SX.Short.Statements.OrderedDelay
public import HeatCubicPrefixSlide
public import HeatCubicArmMarginal

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

open SKSharp.Path Thermal
namespace ShortOrderedChart
variable {a : ℕ} (c : ShortOrderedChart a)
def allFresh (R : ShortOrderedRoute) : Prop :=
  a ∈ Finset.Icc 3 4 ∧ R ∈ c.panels ∧ shortOrderedLive R (Finset.range a) ∧
    fresh R (Finset.range a)
structure Moved (R : ShortOrderedRoute) where
  m : ℕ
  S : Spine (Name (JointName 1))
  T : Fin m → CompactTree (Name (JointName 1))
  frame : Frame R.tree c.p (jointTree (![c.q],c.p))
    (.inl (none,false)) (.inl (none,true)) S T

end ShortOrderedChart

namespace ShortOrderedData
variable {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
variable {c : ShortOrderedChart a} {R : ShortOrderedRoute} (f : c.Moved R)

def scaledPair (R : ShortOrderedRoute) (σ : Times) (i : ℕ) (x y : Configuration d.D.N) :=
  let t := σ (R.tree.sharedLevel (mark i false) (mark i true))
  SKUpper.clip d.cut (overlap d.D.N x y - expectedSelfOverlap d.D t) / d.cut

def rise (z : ShortOrderedZ) (σ : Times) :=
  let τ := c.set z.2 z.2 σ
  let S := f.S.retimeClocks τ
  let T := fun i => (f.T i).retimeClocks τ
  let I := Finset.range a
  let F := armProduct d.D S T I markLeft markRight (d.scaledPair R σ)
  if ¬ShortOrderedChart.hit R z σ ∧ c.legal R z.2 z.2 σ ∧ c.legal R z.2 z.1 σ then
    d.cut^a * ∑ i ∈ usedChildren T I markLeft markRight,
      ∑ ξ : SideOutcome d.D.N S, armEnergy d.D (trialSideMass d.D S ξ) (T i) (F i ξ) z.2 z.1
  else 0

def RiseBound (k : ℕ) : Prop :=
  ∀ {a} (c : ShortOrderedChart a) R, c.allFresh R → ∀ f : c.Moved R,
    SlotsAE d.ν (fun σ =>
      Integrable (fun z => d.delta c R (Finset.range a) Prod.fst z σ) d.χ ∧
      ∀ᵐ z ∂d.χ, |d.delta c R (Finset.range a) Prod.fst z σ| ≤
        (k:ℝ)^2*d.H*d.rise f z σ) R.freeSlots id

def EnergyBound (k : ℕ) : Prop :=
  ∀ {a} (c : ShortOrderedChart a) R, c.allFresh R → ∀ f : c.Moved R,
    SlotsAE d.ν (fun σ =>
      ∃ F : Level → ℝ, Monotone F ∧
        F 1-F 0 ≤ k*d.envelope R (Finset.range a) 0 σ ∧
        ∀ᵐ z ∂d.χ, d.rise f z σ ≤ F z.1-F z.2) R.freeSlots id

def FixedCost (k : ℕ) : Prop :=
  ∀ {a} (c : ShortOrderedChart a) R, c.allFresh R →
    SlotsAE d.ν (fun σ =>
      d.Cost (fun z => d.delta c R (Finset.range a) Prod.fst z σ)
        ((k:ℝ)^3*d.H^2*d.envelope R (Finset.range a) 0 σ)) R.freeSlots id

def FreshCost (k : ℕ) : Prop :=
  ∀ {a} (c : ShortOrderedChart a) R, c.allFresh R →
    d.Cost (d.diff c R (Finset.range a) Prod.fst) (2*d.err k a)

end ShortOrderedData

def ShortOrderedRiseBoundStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Scalar k → d.RiseBound k

def ShortOrderedEnergyBoundStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.EnergyBound k

def ShortOrderedStieltjesStatement : Prop :=
  ∀ (χ : Measure ShortOrderedZ) [IsFiniteMeasure χ] (H : ℝ), 0 ≤ H →
    (∀ᵐ z ∂χ, z.2 ≤ z.1) → (∀ t, χ.real {z | z.2 ≤ t ∧ t ≤ z.1} ≤ H) →
    ∀ F : Level → ℝ, Monotone F →
      Integrable (fun z => F z.1-F z.2) χ ∧ (∫ z, F z.1-F z.2 ∂χ) ≤ H*(F 1-F 0)

def ShortOrderedFixedCostStatement : Prop :=
  ShortOrderedStieltjesStatement → ∀ {s n} (d : ShortOrderedData s n) k, d.Good k →
    d.RiseBound k → d.EnergyBound k → d.FixedCost k

def ShortOrderedFreshSumStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Panels k → d.FixedCost k → d.FreshCost k

def ShortOrderedFreshStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Panels k → d.Scalar k → d.FreshCost k

end
end SKSharp
