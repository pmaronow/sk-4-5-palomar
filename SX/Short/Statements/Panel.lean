module
public import SX.Short.Statements.Local
public import SX.Short.Statements.PrimitiveTargets
public import HeatFarEnvelope
public import HeatTwoFullPrice
public import EnergyThermalUpperBudgetAt
public import UpperSharp

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

open QuantitativePaper QuantitativeFollowup Heat Heat.Placement Heat.Sites Heat.MarkedNames
open Heat.CompactShape Heat.Cubic Heat.Spine History Cavity SKSharp.Path Thermal

abbrev ShortRoute (h : ℕ) := Route (Name (JointName h))

structure ShortPanel (h a : ℕ) where
  v : Fin h → Level
  p : Level
  tags : List (Name (JointName h) × Level)
  ordered : (List.ofFn v ++ [p]).Pairwise (· < ·)
  interior : ∀ q ∈ List.ofFn v ++ [p], q ∈ Ioo (0:Level) 1
  valid : CombPanel (none,false) (none,true) p 0 (jointPast v) tags (Finset.range a)

namespace ShortPanel
variable {h a : ℕ} (c : ShortPanel h a)
abbrev rs := routes 0 c.tags (jointTree (c.v,c.p))
def live (_c : ShortPanel h a) (R : ShortRoute h) :=
  ∀ i ∈ Finset.range a, ¬R.tree.shareLeaf (mark i false) (mark i true)
def allFree (_c : ShortPanel h a) (R : ShortRoute h) :=
  ∀ i ∈ Finset.range a, R.tree.sharedLevel (mark i false) (mark i true) ∈ R.freeSlots
def mixed (R : ShortRoute h) := R ∈ c.rs ∧ c.live R ∧ ¬c.allFree R

def clock (t : JointTimes h) (σ : Times) : Times :=
  let ω := (List.finRange h).foldl (fun τ i => Function.update τ (c.v i) (t.1 i)) σ
  Function.update (Function.update (Function.update ω c.p t.2) 0 0) 1 1
def tree (R : ShortRoute h) (t : JointTimes h) (σ : Times) :=
  R.tree.retimeClocks (c.clock t σ)
def legal (R : ShortRoute h) (t : JointTimes h) (σ : Times) :=
  ∀ d ∈ R.draws, d.Allows (c.clock t σ)

variable {s n} {x : ShortCase s n} (f : ShortFrame x)
def coeff (R : ShortRoute h) (t : JointTimes h) (σ : Times) :=
  R.factor (.ofFree x.D.s (freeMeasure x.D)) (c.clock t σ) *
    scalarFactor f.Q x.D.profile.val (Heat.Sites.pair (none,false) (none,true))
      (Finset.range a) (c.tree R t σ)
def phys (R : ShortRoute h) (t : JointTimes h) (G : JointTest h x.D.N) (σ : Times) :=
  productMoment x.D f.ht.1 G (Finset.range a) (c.tree R t σ)
def term (R : ShortRoute h) (t : JointTimes h) (G : JointTest h x.D.N) :=
  integrateSlots (freeMeasure x.D) (fun σ => c.coeff f R t σ*c.phys f R t G σ) R.freeSlots id

def total (t : JointTimes h) (G : JointTest h x.D.N) (keep : ShortRoute h → Prop) :=
  (f.Q.alpha/2)^a/(a.factorial:ℝ)*
    (c.rs.map fun R => if keep R then c.term f R t G else 0).sum

def localMark (t : JointTimes h) (i : Option (Fin h)) := i.elim t.2 t.1

def cross (R : ShortRoute h) (t : JointTimes h) (σ : Times) (i : Option (Fin h))
    (j e : ℕ) :=
  let T := c.tree R t σ
  let X := fun w : Name (JointName h) → Configuration x.D.N =>
    overlap x.D.N (w (.inl (i,false))) (w (.inl (i,true))) - expectedSelfOverlap x.D (localMark t i)
  if c.legal R t σ then T.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
    (fun w => |X w / x.W|^e * (markedFluctuation x.D j T w)^2) else 0

def taggedCross (R : ShortRoute h) (t : JointTimes h) (σ : Times) (i j e : ℕ) :=
  let T := c.tree R t σ
  if c.legal R t σ then T.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
    (fun w => |markedFluctuation x.D i T w / x.W|^e * (markedFluctuation x.D j T w)^2) else 0

def charged (_c : ShortPanel h a) (R : ShortRoute h) (j : ℕ) : Prop :=
  j ∈ Finset.range a ∧ R.tree.sharedLevel (mark j false) (mark j true) ∈ R.freeSlots
end ShortPanel

def ShortPanelExistStatement : Prop :=
  ∀ h a : ℕ, a ∈ Finset.Icc 2 4 → Nonempty (ShortPanel h a)

def ShortPanelLabelsStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) {h a : ℕ} (c : ShortPanel h a),
  a ∈ Finset.Icc 2 4 → ∀ t ∈ jointDomain x.D h (· ≤ ·), ∀ G : JointTest h x.D.N,
    combTaylorTerm x.D f.ht.1 f.Q (none,false) (none,true) G (jointTree t) shortTiePool a =
      c.total f t G c.live ∧
    shortFreshTerm x.D f.ht.1 f.Q t G a = c.total f t G (fun R => c.live R ∧ c.allFree R)

def ShortPanelTraceStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) {h : ℕ}, 0 < h →
    ∀ a ∈ Finset.Icc 3 4, ∀ t ∈ jointDomain x.D h (· ≤ ·), ∀ G,
    f.T.terms h (t,G) (if a = 3 then 6 else 7) =
      combTaylorTerm x.D f.ht.1 f.Q (none,false) (none,true) G (jointTree t) shortTiePool a

def ShortPanelCountStatement : Prop :=
  ∃ k : ℕ, ∀ {h a : ℕ} (c : ShortPanel h a), a ∈ Finset.Icc 2 4 →
    c.rs.length ≤ 2^(k*(h+1)^2) ∧
    ∀ {s n} {x : ShortCase s n} (f : ShortFrame x), ∀ R ∈ c.rs, ∀ t σ,
    |c.coeff f R t σ| ≤ (2:ℝ)^(k*(h+1)^2)

namespace ShortCase
variable {s n} (x : ShortCase s n)
def star := x.r*x.A^(-(1/3:ℝ))
def global (k : ℕ) :=
  Integrable (replicaVariance x.D) (freeMeasure x.D) ∧ shortFreeVariance x.D ≤ (k:ℝ)*x.star^2
def third (k : ℕ) :=
  ShortBill x.η₀ (fun q => replicaMoment x.D q 1 3) ((k:ℝ)*x.A^(1/100:ℝ)/x.M)

def Delayed (Z : Type) [MeasurableSpace Z] (k : ℕ) :=
  ∀ (χ : Measure Z) [IsFiniteMeasure χ] (t : Z → Level), Measurable t → χ.map t ≤ x.η₀ →
  ∀ m ≤ x.d, ∀ e, 2 ≤ e → Even e → e ≤ 8*(m+3) →
    ∃ b : Budget, ∃ u : ℝ, 0 < u ∧ b.Valid x.D χ t ∧ b.h = Real.sqrt x.r ∧ b.w = x.W ∧ b.j+1 = e ∧
    Moving.primary b u ≤ Sides.price m k ∧ Moving.secondary b u ≤ x.r^12 ∧
    (e = 2 → x.W^2*Moving.primary b u ≤ (k:ℝ)*x.star^2)

def Far (Z : Type) [MeasurableSpace Z] (k : ℕ) :=
  ∀ (χ : Measure Z) [IsFiniteMeasure χ] (t : Z → Level), Measurable t → χ.map t ≤ x.η₀ →
  ∀ m ≤ x.d, ∀ e, 2 ≤ e → Even e → e ≤ 8*(m+3) →
  ∀ (q r : Level) (p : Z → Level), (∀ᵐ z ∂χ, |(p z:ℝ)-(t z:ℝ)| ≤ Real.sqrt x.r) →
    let G := fun z => farEnvelope x.D x.penalty.1 x.W e 2 (t z) (p z) q r
    Moving.Majorant χ G (Sides.price m k*(replicaVariance x.D q+x.r^12)) ∧
    (e = 2 → Moving.Majorant χ (fun z => x.W^2*G z)
      ((k:ℝ)*(x.star^2*replicaVariance x.D q+x.r^12)))

def Support (Z : Type) [MeasurableSpace Z] (k : ℕ) :=
  x.global k ∧ x.third k ∧ x.Far Z k
end ShortCase

def ShortSupportStatement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (s : ShortScope),
  ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n, (k:ℝ) ≤ x.A →
    ∀ _ : ShortFrame x, x.Support Z k

def ShortDefectStatement : Prop := ShortFrequently (fun x _ k => x.global k)
def ShortThirdStatement : Prop :=
  TwigMomentsStatement → ShortFrequently (fun x _ k => x.third k)
def ShortDelayStatement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (s : ShortScope) (a : ℕ),
  ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n, (k:ℝ) ≤ x.A →
    x.global a → x.Delayed Z k
def ShortFarStatement : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (s : ShortScope) (a : ℕ),
  ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n, (k:ℝ) ≤ x.A →
    x.Delayed Z a → x.Far Z k

def ShortPruneStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) {h a} (c : ShortPanel h a),
    ∀ R ∈ c.rs, c.live R → ∀ j, c.charged R j → ∀ e : ℕ, 2 ≤ e →
    ∀ t ∈ jointDomain x.D h (· ≤ ·), ∀ σ : Times, σ 0 = 0 →
    let q := σ (R.tree.sharedLevel (mark j false) (mark j true))
    (∀ y ∈ R.freeSlots, σ y ∉ List.ofFn t.1 ++ [t.2]) →
    let eligible := fun (p r : Level) => p ∈ (List.ofFn t.1 ++ [t.2]) ∧ r ∈ 0::R.freeSlots
    let bound := fun l : Level × ℝ => ∃ p r, eligible p r ∧ l.2 ≤
      farEnvelope x.D f.ht.1 x.W e 2 l.1 p q (σ r)
    (∀ i, bound (ShortPanel.localMark t i, c.cross f R t σ i j e)) ∧
    ∀ i ∈ Finset.range a, R.tree.sharedLevel (mark i false) (mark i true) ∉ R.freeSlots →
      bound ((c.tree R t σ).sharedLevel (mark i false) (mark i true), c.taggedCross f R t σ i j e)

end
end SKSharp
