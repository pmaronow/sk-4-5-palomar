module

public import SX.Short.Statements.MeanCore
public import HeatCubicIntegratedBudget
public import HeatCubicProductMoment
public import PlacementInnerSlots
public import LowerReplicaMoments

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale History Heat Heat.MarkedNames Heat.Placement Heat.Sites Cavity
open Heat.CompactShape Heat.Cubic Heat.Spine SKSharp.Path Thermal

namespace Mean

variable {s n} {x : ShortCase s n} {a : ℕ}
variable (f : ShortFrame x) (c : ShortPanel 0 a) (R : ShortRoute 0)

abbrev slot (j : ℕ) := R.tree.sharedLevel (mark j false) (mark j true)
def charged := (Finset.range a).filter (c.charged R)
def localAt {a : ℕ} (i : ℕ) := i ∈ Finset.range a ∧ slot R i ∉ R.freeSlots
def clean (σ : Times) (p : Level) := ∀ z ∈ R.freeSlots, σ z ≠ p

def reading (z : Level × Times) : ℝ :=
  if z.1 ∈ carrier x then
    c.coeff f R (chart z.1) z.2 * c.phys f R (chart z.1) (fun _ => 1) z.2
  else 0
def term (p : Level) := c.term f R (chart p) (fun _ => 1)
def total (D : Trial) (σ : Times) :=
  frozenReplicaTotal D R.tree (charged c R) σ 1

def table (p : Level) :=
  (f.Q.alpha/2)^a / (a.factorial : ℝ) *
    (c.rs.map fun V => if c.mixed V then term f c V p else 0).sum

def smallPanel (u : ℕ) :=
  c.rs.length ≤ 2^u ∧ ∀ V ∈ c.rs, ∀ p σ, |c.coeff f V (chart p) σ| ≤ (2:ℝ)^u

def geometry : Prop :=
  R.freeSlots.Nodup ∧ 0 ∉ R.freeSlots ∧ R.freeSlots.length ≤ 8 ∧
  ∀ p ∈ carrier x, ∀ σ : Times,
    (¬c.legal R (chart p) σ → c.coeff f R (chart p) σ = 0) ∧
    (c.legal R (chart p) σ →
      let T := c.tree R (chart p) σ
      T.orderedForks ∧ T.labels = (active (Finset.range a)).val ∧
      ∀ j ∈ Finset.range a, ¬T.shareLeaf (mark j false) (mark j true) ∧
        T.sharedLevel (mark j false) (mark j true) =
          if slot R j ∈ R.freeSlots then σ (slot R j) else p)

def regular : Prop :=
  Measurable (reading f c R) ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖reading f c R z‖ ≤ C

def pointCap (i : ℕ) (p : Level) (σ : Times) : ℝ :=
  8*replicaMoment x.D p 1 3 +
    ∑ j ∈ charged c R, (x.star*replicaVariance x.D (σ (slot R j)) +
      x.W^2*c.taggedCross f R (chart p) σ i j 2/x.star)

def blocks (i u : ℕ) : Prop :=
  ∀ p ∈ carrier x, ∀ σ, |reading f c R (p,σ)| ≤ (2:ℝ)^u * pointCap f c R i p σ

def far (i k : ℕ) : Prop :=
  ∀ j ∈ charged c R, ∀ σ : Times, σ 0 = 0 →
    Moving.Majorant x.η₀ (fun p => x.W^2*c.taggedCross f R (chart p) σ i j 2)
      (9*(k:ℝ)*(x.star^2*replicaVariance x.D (σ (slot R j))+x.r^12))

def bill (x : ShortCase s n) (u k : ℕ) (v : ℝ) :=
  (2:ℝ)^u * (8*((k:ℝ)*x.A^(1/100:ℝ)/x.M) + 36*k*x.r^12/x.star + (1+9*k)*x.star*v)

def sections (u k : ℕ) : Prop :=
  ∀ σ : Times, σ 0 = 0 →
    listAbs x.η₀ (fun p => reading f c R (p,σ)) ≤ bill x u k (total c R x.D σ)

abbrev routeCap (x : ShortCase s n) (u k : ℕ) := bill x u k (4*((k:ℝ)*x.star^2))
def tableCap (x : ShortCase s n) (u k : ℕ) :=
  (1+s.β^2)^4 * (2:ℝ)^u * routeCap x u k

def TableStatement : Prop :=
  ShortPanelLabelsStatement → ∀ {s n} {x : ShortCase s n} (f : ShortFrame x), Core f →
    ∀ {a} (c : ShortPanel 0 a), a ∈ Finset.Icc 3 4 → f.meanHigh a =ᵐ[x.η₀] table f c

def GeometryStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) {a} (c : ShortPanel 0 a),
    a ∈ Finset.Icc 3 4 → ∀ R, c.mixed R → geometry f c R

def RegularStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) {a} (c : ShortPanel 0 a),
    ∀ R, c.mixed R → geometry f c R → ∀ u, smallPanel f c u → regular f c R

def YoungStatement : Prop :=
  ∀ a ∈ Finset.Icc 3 4, ∀ J ⊆ Finset.range a, ∀ i ∈ Finset.range a, i ∉ J →
    ∀ t : ℝ, 0 < t → ∀ X : ℕ → ℝ, (∀ j ∈ Finset.range a, |X j| ≤ 2) →
      |∏ j ∈ Finset.range a, X j| ≤
        2 * (∑ j ∈ Finset.range a \ J, |X j|^3) +
          ∑ j ∈ J, (t + X i^2/t)*X j^2

def PowersStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) {a} (c : ShortPanel 0 a),
    ∀ R, c.mixed R → geometry f c R → ∀ p ∈ carrier x, ∀ σ,
    c.legal R (chart p) σ →
    let T := c.tree R (chart p) σ
    let ev := T.namedEval (trialCompleted x.D f.ht.1) x.D.profile.val x.D.s
    (∀ j ∈ Finset.range a \ charged c R, ev (fun w => |markedFluctuation x.D j T w|^3) =
      replicaMoment x.D p 1 3) ∧
    ∀ j ∈ charged c R, ev (fun w => (markedFluctuation x.D j T w)^2) =
      replicaVariance x.D (σ (slot R j))

def BlocksStatement : Prop :=
  YoungStatement → PowersStatement →
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) {a} (c : ShortPanel 0 a),
    a ∈ Finset.Icc 3 4 → ∀ R, c.mixed R → geometry f c R →
    ∀ i, localAt (a := a) R i → ∀ u, smallPanel f c u → blocks f c R i u

def FarStatement : Prop :=
  ShortPruneStatement → ∀ {s n} {x : ShortCase s n} (f : ShortFrame x), Core f →
    ∀ {a} (c : ShortPanel 0 a) R, c.mixed R → geometry f c R →
    ∀ i, localAt (a := a) R i → ∀ k, x.Far Level k → far f c R i k

def SectionsStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x), Base x →
    ∀ {a} (c : ShortPanel 0 a), a ∈ Finset.Icc 3 4 → ∀ R, c.mixed R →
    regular f c R → ∀ i u k, blocks f c R i u → far f c R i k → x.third k → sections f c R u k

def SlotsStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x), Base x →
    ∀ {a} (c : ShortPanel 0 a), a ∈ Finset.Icc 3 4 → ∀ R, c.mixed R →
    geometry f c R → regular f c R → ∀ u k, sections f c R u k → x.global k →
    ShortBill x.η₀ (term f c R) (routeCap x u k)

def SumStatement : Prop :=
  PhysicalNormalizationStatement →
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x) {a} (c : ShortPanel 0 a),
    a ∈ Finset.Icc 3 4 → f.meanHigh a =ᵐ[x.η₀] table f c →
    ∀ u k, smallPanel f c u →
    (∀ R, c.mixed R → ShortBill x.η₀ (term f c R) (routeCap x u k)) →
    ShortBill x.η₀ (f.meanHigh a) (tableCap x u k)

def TableRateStatement : Prop :=
  ∀ (s : ShortScope) (u k : ℕ), ∀ᶠ l : ℕ in atTop, ∀ n, ∀ x : ShortCase s n,
    tableCap x u k ≤ cash x l

def RouteStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x), Core f →
    ∀ {a} (c : ShortPanel 0 a), a ∈ Finset.Icc 3 4 → ∀ u k, smallPanel f c u → x.Support Level k →
    ∀ R, c.mixed R → ShortBill x.η₀ (term f c R) (routeCap x u k)

def HighStatement : Prop :=
  ShortInputs → ShortFrequently (fun x f k =>
    ∀ a ∈ Finset.Icc 3 4, ShortBill x.η₀ (f.meanHigh a) (cash x k))

end Mean

end
end SKSharp
