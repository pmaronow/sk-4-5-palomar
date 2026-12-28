module
public import SX.Short.Statements.OrderedPanels
public import UWindowListBudget
public import MovingReadout

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

open SKSharp.Path Thermal
namespace ShortOrderedData
variable {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
abbrev scale := d.x.r*d.x.A^(-(1/3:ℝ))
abbrev B (k : ℕ) := (k:ℝ)^2 * d.scale^2 / d.x.W^2
abbrev F (b : Bool) (z : ShortOrderedZ) (ω : Point d.D) :=
  Y d.D (shortOrderedEnd b z) ω/d.x.W

def delayData (k : ℕ) (E : ℝ) := balanced (root n) d.x.W (fineDensity d.x.A d.x.v)
  ((k:ℝ)*(ell n)^21) d.x.v 1 E (d.B k) (order n) 1 (BudgetScale.cutoff n)

def Innovation (k : ℕ) (b : Bool) (E : ℝ) : Prop :=
  E ∈ Icc 0 ((k:ℝ)*(ell n)^(100*(s.B+1))*d.x.r^3) ∧
  MomentBound (law d.D) (2*order n+2) (collect d.χ (shortOrderedEnd b) (innovation d.D)) E

def LocalPowers (k : ℕ) : Prop :=
  ∀ b : Bool, Integrable (fun z => ∫ ω, |d.F b z ω|^2 ∂law d.D) d.χ ∧
    (∫ z, ∫ ω, |d.F b z ω|^2 ∂law d.D ∂d.χ) ≤ d.B k ∧
    ∀ᵐ z ∂d.χ, ∀ j ∈ ({2*(2*(2*order n+2)),(2+BudgetScale.cutoff n)*(order n+1)} : Finset ℕ),
      MomentBound (law d.D) j (d.F b z) (k*(ell n)^21) ∧
      replicaMoment d.D (shortOrderedEnd b z) d.x.W j ≤ (k*(ell n)^21)^j

def Valid (k : ℕ) (b : Bool) (u : Budget) : Prop :=
  let _ : IsFiniteMeasure d.π := d.pair.actual.finite
  let _ : IsFiniteMeasure d.χ := isFiniteMeasure_of_le d.π d.pair.history.dominated
  u.Valid d.D d.χ (shortOrderedEnd b) ∧ u.w = d.x.W ∧ u.h = Real.sqrt d.x.r ∧ u.j = 1 ∧
    d.x.W^2*Moving.primary u (threshold n) ≤ (k:ℝ)^3*d.scale^2 ∧
    d.x.W^2*Moving.secondary u (threshold n) ≤ d.x.r^12

def Delayed (k : ℕ) := ∀ b, ∃ u, d.Valid k b u

variable (c : ShortOrderedChart a) (R : ShortOrderedRoute)

def mixedSquare (i j : ℕ) (b : Bool) (σ : Times) (z : ShortOrderedZ) :=
  let t := shortOrderedEnd b z
  let U := R.tree.retimeClocks (c.set z.2 t σ)
  if c.legal R z.2 t σ then
    U.namedEval (trialCompleted d.D d.f.ht.1) d.D.profile.val d.D.s
      (fun w => (markedFluctuation d.D i U w)^2 * (markedFluctuation d.D j U w)^2)
  else 0

def localSlot (R : ShortOrderedRoute) (i : ℕ) :=
  R.tree.sharedLevel (mark i false) (mark i true) ∉ R.freeSlots

def double (c : ShortOrderedChart a) (R : ShortOrderedRoute) (i j : ℕ) : Prop :=
  a ∈ Finset.Icc 3 4 ∧ R ∈ c.panels ∧ shortOrderedLive R (Finset.range a) ∧
  i ∈ Finset.range a ∧ j ∈ Finset.range a ∧ localSlot R i ∧ ¬localSlot R j

def Pruning : Prop :=
  ∀ {a} (c : ShortOrderedChart a) R i j, double c R i j → ∀ b,
    SlotsAE d.ν (fun σ =>
      let y := σ (R.tree.sharedLevel (mark j false) (mark j true))
      Integrable (d.mixedSquare c R i j b σ) d.χ ∧
      ∀ᵐ z ∂d.χ, d.mixedSquare c R i j b σ z = 0 ∨
        ∃ e : Bool, ∃ t ∈ (0 :: R.freeSlots), ∃ f : Point d.D → ℝ,
          Moving.Projected (law d.D) (oneLeaf d.D (shortOrderedEnd e z) d.x.W 2)
            (history d.D ((shortOrderedEnd e z:ℝ)-Real.sqrt d.x.r))
            (history d.D ((shortOrderedEnd e z:ℝ)+Real.sqrt d.x.r)) (past d.D (σ t)) f ∧
          Integrable (fun ω => f ω * splitWeight d.D y ω) (law d.D) ∧
          d.mixedSquare c R i j b σ z = d.x.W^2*Delay.markTest (law d.D) (splitWeight d.D y) f)
      R.freeSlots id

def SectionCost (k : ℕ) : Prop :=
  ∀ {a} (c : ShortOrderedChart a) R i j, double c R i j → ∀ b,
    SlotsAE d.ν (fun σ =>
      let y := σ (R.tree.sharedLevel (mark j false) (mark j true))
      d.Cost (d.mixedSquare c R i j b σ)
        ((k:ℝ)^5*(d.scale^2*replicaMoment d.D y 1 2+d.x.r^12))) R.freeSlots id

def CrossCost (k : ℕ) : Prop :=
  ∀ {a} (c : ShortOrderedChart a) R i j, double c R i j → ∀ b,
    d.Cost (fun z => integrateSlots d.ν (fun σ => d.mixedSquare c R i j b σ z) R.freeSlots id)
      ((k:ℝ)^5*(d.scale^2*d.D₂+d.x.r^12))

def Prescribed (k : ℕ) : Prop :=
  ∀ {a} (c : ShortOrderedChart a), a ∈ Finset.Icc 3 4 → ∀ R ∈ c.panels,
    shortOrderedLive R (Finset.range a) → ¬ShortOrderedChart.fresh R (Finset.range a) →
    ∀ b, d.Cost (d.panel c R (Finset.range a) (shortOrderedEnd b))
      ((d.W k)^12*d.H/d.x.M)

end ShortOrderedData

def ShortOrderedInnovationStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → ∀ b, ∃ E, d.Innovation k b E)

def ShortOrderedLocalPowersStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.LocalPowers k)

def ShortOrderedValidStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.LocalPowers k →
    ∀ b E, d.Innovation k b E → d.Valid k b (d.delayData k E))

def ShortOrderedPruningStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.Pruning)

def ShortOrderedSectionCostStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Delayed k → d.Pruning → d.SectionCost k

def ShortOrderedCrossCostStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.SectionCost k → d.CrossCost k

def ShortOrderedYoungStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.Scalar k → d.CrossCost k → d.Prescribed k)

def ShortOrderedPrescribedStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.Scalar k → d.Prescribed k)

end
end SKSharp
