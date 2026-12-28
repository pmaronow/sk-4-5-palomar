module
public import SX.Short.Statements.OrderedBase

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

open SKSharp.Path
abbrev ShortOrderedRoute := Route (Name (JointName 1))

structure ShortOrderedChart (a : ℕ) where
  q : Level
  p : Level
  slots : List (Name (JointName 1) × Level)
  hq : 0 < q
  hp : q < p
  ht : p < 1
  panel : CombPanel (none,false) (none,true) p 0 (jointPast ![q]) slots (Finset.range a)

namespace ShortOrderedChart
variable {a : ℕ} (c : ShortOrderedChart a)
abbrev panels := routes 0 c.slots (jointTree (![c.q],c.p))
def set (q p : Level) (σ : Times) :=
  Function.update (Function.update (Function.update (Function.update σ 0 0) 1 1) c.q q) c.p p
def active (R : ShortOrderedRoute) (I : Labels) := OffPair R.tree c.p I
def fresh (R : ShortOrderedRoute) (I : Labels) :=
  ∀ i ∈ I, R.tree.sharedLevel (mark i false) (mark i true) ∈ R.freeSlots
def hit (R : ShortOrderedRoute) (z : ShortOrderedZ) (σ : Times) :=
  ∃ r ∈ R.freeSlots, σ r ∈ Icc z.2 z.1
def legal (R : ShortOrderedRoute) (q p : Level) (σ : Times) :=
  ∀ e ∈ R.draws, e.Allows (c.set q p σ)
end ShortOrderedChart

def shortOrderedLive (R : ShortOrderedRoute) (I : Labels) : Prop :=
  ∀ i ∈ I, ¬R.tree.shareLeaf (mark i false) (mark i true)

namespace ShortOrderedData
variable {s : ShortScope} {n a : ℕ} (d : ShortOrderedData s n)
variable (c : ShortOrderedChart a) (R : ShortOrderedRoute)

abbrev weights := CompactWeights.ofFree d.D.s d.ν
def between (p : ShortOrderedZ → Level) :=
  Measurable p ∧ ∀ᵐ z ∂d.χ, p z ∈ Icc z.2 z.1

def coeff (q p : Level) (σ : Times) :=
  let τ := c.set q p σ
  R.factor d.weights τ * scalarFactor d.Q d.D.profile.val
    (Heat.Sites.pair (none,false) (none,true)) (Finset.range a) (R.tree.retimeClocks τ)
def phys (I : Labels) (φ : ℝ → ℝ) (q p : Level) (σ : Times) :=
  endpointProductMoment d.D d.f.ht.1 φ (shortTieClip d.D d.H q) I
    (R.tree.retimeClocks (c.set q p σ))

def panel (I : Labels) (p : ShortOrderedZ → Level) (z : ShortOrderedZ) :=
  integrateSlots d.ν (fun σ => d.coeff c R z.2 (p z) σ * d.phys c R I id z.2 (p z) σ)
    R.freeSlots id

abbrev cut := d.x.r^(3/100:ℝ)
def price (k j : ℕ) := (d.W k)^5 * d.H^2 *
    (if j = 1 then Real.sqrt d.D₂ else d.cut^(j-2)*d.D₂)
def clipIns (j : ℕ) : ℝ → ℝ := if j ≤ 2 then id else SKUpper.clip d.cut

def delta (I : Labels) (p : ShortOrderedZ → Level) (z : ShortOrderedZ) (σ : Times) :=
  if ¬ShortOrderedChart.hit R z σ ∧ c.legal R z.2 z.2 σ ∧ c.legal R z.2 (p z) σ then
    d.coeff c R z.2 (p z) σ *
      (d.phys c R I (d.clipIns I.card) z.2 z.2 σ -
        d.phys c R I (d.clipIns I.card) z.2 (p z) σ)
  else 0

def change (I : Labels) (p : ShortOrderedZ → Level) (z : ShortOrderedZ) :=
  integrateSlots d.ν (d.delta c R I p z) R.freeSlots id
def diff (I : Labels) (p : ShortOrderedZ → Level) (z : ShortOrderedZ) :=
  d.panel c R I Prod.snd z - d.panel c R I p z
def omitted (I : Labels) (p : ShortOrderedZ → Level) (z : ShortOrderedZ) :=
  d.diff c R I p z - d.change c R I p z

def envelope (I : Labels) (q : Level) (σ : Times) :=
  ∑ i ∈ I,
    let t := R.tree.sharedLevel (mark i false) (mark i true)
    let x := if t ∈ R.freeSlots then σ t else q
    let V := replicaMoment d.D x 1 2
    if I.card = 1 then Real.sqrt V else d.cut^(I.card-2)*V

def strip (I : Labels) (z : ShortOrderedZ) (σ : Times) :=
  (d.H + if ShortOrderedChart.hit R z σ then 1 else 0) * d.envelope R I z.2 σ

def isolates (j : ℕ) (I : Labels) (c : ShortOrderedChart a) (R : ShortOrderedRoute) :=
  a ∈ Finset.Icc 2 4 ∧ R ∈ c.panels ∧ I ⊆ Finset.range a ∧ I.Nonempty ∧ j = I.card ∧
    c.active R I ∧ (3 ≤ j → ShortOrderedChart.fresh R I)

def Scalar (k : ℕ) : Prop :=
  ∀ {a} (c : ShortOrderedChart a), a ∈ Finset.Icc 2 4 → ∀ R ∈ c.panels, ∀ᵐ z ∂d.χ,
    ∀ p ∈ Icc z.2 z.1, ∀ σ : Times,
      |d.coeff c R z.2 p σ| ≤ k ∧
      (¬ShortOrderedChart.hit R z σ →
        ((c.legal R z.2 z.2 σ ↔ c.legal R z.2 p σ) ∧
        |d.coeff c R z.2 z.2 σ - d.coeff c R z.2 p σ| ≤ k*d.H))

def Physical (k : ℕ) : Prop :=
  ∀ {a} (c : ShortOrderedChart a) R I, isolates I.card I c R →
    ∀ p, d.between p → ∀ᵐ z ∂d.χ, SlotsAE d.ν (fun σ =>
      c.legal R z.2 (p z) σ →
      |d.phys c R I (d.clipIns I.card) z.2 (p z) σ| ≤ k*d.H*d.envelope R I z.2 σ ∧
      |d.phys c R I id z.2 (p z) σ - d.phys c R I (d.clipIns I.card) z.2 (p z) σ| ≤
        (if I.card ≤ 2 then 0 else d.H*d.x.r^10)) R.freeSlots id

def Sweep (k : ℕ) : Prop :=
  ∀ {a} (c : ShortOrderedChart a) R I, isolates I.card I c R →
    let F := fun z => integrateSlots d.ν (d.strip R I z) R.freeSlots id
    d.Cost F (k*d.H*(if I.card = 1 then Real.sqrt d.D₂ else d.cut^(I.card-2)*d.D₂))

abbrev err (k j : ℕ) := d.price k j + (d.W k)^5*d.H*d.x.r^10
def Panels (k : ℕ) : Prop :=
  ∀ {a} (c : ShortOrderedChart a) R I, isolates I.card I c R →
    ∀ p, d.between p → Integrable (d.panel c R I p) d.χ ∧ Integrable (d.change c R I p) d.χ ∧
      d.Cost (d.omitted c R I p) (d.err k I.card)
end ShortOrderedData

def ShortOrderedChartsStatement : Prop :=
  ∀ a ∈ Finset.Icc 2 4, Nonempty (ShortOrderedChart a)

def ShortOrderedScalarStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.Scalar k)

def ShortOrderedPhysicalStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.Physical k)

def ShortOrderedSweepStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k → d.Sweep k

def ShortOrderedOmitStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Good k →
    d.Scalar k → d.Physical k → d.Sweep k → d.Panels k

def ShortOrderedPanelsStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Good k → d.Panels k ∧ d.Scalar k)

end
end SKSharp
