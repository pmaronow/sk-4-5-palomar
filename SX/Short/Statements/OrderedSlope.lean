module
public import SX.Short.Statements.OrderedPanels
public import UShortFractionPrice

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

structure ShortOrderedFour where
  c : ShortOrderedChart 2
  i : ℕ
  j : ℕ
  neq : i ≠ j
  pool : Finset.range 2 = ({i,j} : Labels)
  order : c.slots.map Prod.fst = marks i ++ marks j

namespace ShortOrderedFour
variable (e : ShortOrderedFour)
def onSlope (R : ShortOrderedRoute) :=
  e.c.active R {e.i} ∧ ¬R.tree.shareLeaf (mark e.j false) (mark e.j true) ∧
    R.tree.sharedLevel (mark e.j false) (mark e.j true) = e.c.p
end ShortOrderedFour

namespace ShortOrderedData
variable {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)

def slope (p : ShortOrderedZ → Level) (z : ShortOrderedZ) :=
  d.H*d.f.T.slope 1 ((![z.2],p z),fun w => d.G z w / d.H)
def stamped (e : ShortOrderedFour) (p : ShortOrderedZ → Level) (z : ShortOrderedZ) :=
  d.Q.alpha/2 * (d.Q.scalarRate/2) *
    (e.c.panels.map fun R => if e.onSlope R then d.panel e.c R {e.i} p z else 0).sum
def slopeDiff (p : ShortOrderedZ → Level) (z : ShortOrderedZ) :=
  d.slope Prod.snd z - d.slope p z

def fraction (θ : ℝ) (z : ShortOrderedZ) :=
  let l := (varianceMap d.D z.2:ℝ)
  let h := (varianceMap d.D z.1:ℝ)
  (trialClockEquiv d.D d.f.hc).symm (kernelLevel (l+(h-l)*θ))

def SlopeRows (e : ShortOrderedFour) : Prop :=
  ∀ p, d.between p → d.slope p =ᵐ[d.χ] d.stamped e p

def OneArm (e : ShortOrderedFour) : Prop :=
  ∀ R ∈ e.c.panels, e.onSlope R → ∀ p, d.between p →
    d.change e.c R {e.i} p =ᵐ[d.χ] 0

def UniformSlope (k : ℕ) : Prop :=
  ∀ p, d.between p → d.Cost (d.slopeDiff p) ((k:ℝ)^10*d.err k 1)

def Fractions (k : ℕ) : Prop :=
  let μ := volume.restrict (Ioc (0:ℝ) 1)
  let F := fun z θ => d.slopeDiff (d.fraction θ) z
  Integrable (Function.uncurry F) (d.χ.prod μ) ∧
    (∀ᵐ θ ∂μ, d.Cost (fun z => F z θ) ((k:ℝ)^10*d.err k 1)) ∧
    (∀ᵐ z ∂d.χ, Integrable (F z) μ ∧
      d.moving z = -((varianceMap d.D z.1:ℝ)-varianceMap d.D z.2)*(∫ θ, F z θ ∂μ))

end ShortOrderedData

def ShortOrderedFourStatement : Prop :=
  ∀ c : ShortOrderedChart 2, ∃ e : ShortOrderedFour, e.c = c

def ShortOrderedSlopeRowsStatement : Prop :=
  NormalizeStatement → MoveStatement → ∀ {s n} (d : ShortOrderedData s n) k, d.Good k →
    ∀ e, d.SlopeRows e

def ShortOrderedOneArmStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → ∀ e, d.OneArm e

def ShortOrderedUniformSlopeStatement : Prop :=
  NormalizeStatement → ShortOrderedAlong (fun d k => d.Good k → d.Panels k →
    ∀ e, d.SlopeRows e → d.OneArm e → d.UniformSlope k)

def ShortOrderedFractionsStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.UniformSlope k → d.Fractions k

def ShortOrderedSlopePayStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Fractions k → d.Pay d.moving k

def ShortOrderedSlopeStatement : Prop :=
  NormalizeStatement → MoveStatement →
  ShortOrderedAlong (fun d k => d.Good k → d.Panels k → d.Pay d.moving k)

end
end SKSharp
