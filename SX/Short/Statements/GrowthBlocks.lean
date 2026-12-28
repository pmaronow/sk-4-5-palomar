module

public import SX.Short.Statements.GrowthBase

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology

namespace SKSharp
noncomputable section

open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity

namespace GrowthInput
variable {p : GrowthSetup} {N : ℕ} {R : GrowthRow p N} (w : GrowthInput R)

def charge (z : p.T) (i : Fin w.h) {n : ℕ} (t : JointName w.h → Configuration n) : ℝ :=
  overlap n (t (some i,false)) (t (some i,true)) - expectedSelfOverlap R.D ((w.times z).1 i)

def flag (i : Fin w.h) := w.clipped && decide (i.val = 0)

def slot (z : p.T) (i : Fin w.h) : ℝ → ℝ :=
  shortGrowthSlot R.D R.H R.W (w.flag i) ((w.times z).1 i)

def oldSlot (z : p.T) (i : Fin w.h) : JointTest w.h R.D.N :=
  fun t => w.slot z i (w.charge z i t)

def cutSlot (z : p.T) (i : Fin w.h) : JointTest w.h w.n :=
  fun t => w.slot z i (w.charge z i t)

def newSlot (z : p.T) (i : Fin w.h) : Sample R.D → ℝ :=
  fun t => w.slot z i (rawPlanted R.D ((w.times z).1 i) t)

def partialTest (z : p.T) (a : ℕ) : JointTest w.h R.D.N :=
  ((List.finRange w.h).take a).foldl (fun g i =>
    let c := if i.val < w.seed then 0 else w.ev z g
    fun t => (g t - c)*w.oldSlot z i t) (fun _ => 1)

def coeff (z : p.T) (i : Fin (w.h+1)) : ℝ :=
  if i.val = 0 then 1 else
  if i.val < w.seed ∨ (i.val = w.h ∧ w.centered = false) then 0 else
    -w.ev z (w.partialTest z i.val)

def range (i l : ℕ) : Finset (Fin w.h) :=
  Finset.univ.filter fun j => i ≤ j.val ∧ j.val < l

def poly (z : p.T) (v : Fin w.h → ℝ) : ℝ :=
  ∑ i : Fin (w.h+1), w.coeff z i * ∏ j ∈ w.range i.val w.h, v j

def unscreened (z : p.T) : JointTest w.h w.n :=
  fun t => w.poly z (fun i => w.cutSlot z i t)

def num (u : ℕ) : ℝ := 4+2*UpperFlank.momentConstant p.top p.C*(u:ℝ)^7

def degree := 2*(w.h+1)

def rest (t : JointName w.h → Configuration R.D.N) : JointName w.h → Configuration w.n :=
  SKRow.restConfiguration ∘ castConfiguration w.hN ∘ t

end GrowthInput

def growthExpansion : GrowthRule := fun R _ =>
  ∀ w : GrowthInput R, ∀ z,
    (∀ l ≤ w.h, ∀ t, w.partialTest z l t =
      ∑ i ∈ (Finset.univ : Finset (Fin (w.h+1))).filter (fun i => i.val < l),
        w.coeff z i * ∏ j ∈ w.range i.val l, w.oldSlot z j t + if l = 0 then 1 else 0) ∧
    (∀ t, w.full z t = w.poly z (fun i => w.oldSlot z i t)) ∧
    (∀ t, w.cut z t = w.poly z (fun i => SKUpper.clip R.L (w.cutSlot z i t))) ∧
    (∀ t, w.planted z t = w.poly z (fun i => w.newSlot z i t))

def growthChart : GrowthRule := fun R _ =>
  ∀ w : GrowthInput R,
    Measurable w.times ∧ MeasurableSet w.weak ∧
    Measurable (fun z => if w.times z ∈ w.weak then w.full z else fun _ => 0) ∧
    (∀ i, Measurable (fun z => if w.times z ∈ w.weak then w.coeff z i else 0)) ∧
    Measurable (Function.uncurry w.zero)

def growthInvariant : GrowthRule := fun R _ =>
  ∀ w : GrowthInput R, ∀ z,
    Casts R.D w.hN (w.castFull z) (w.full z) ∧ Invariant (w.castFull z) ∧
    IgnoresMovingPair (D := R.D) (w.full z) (none,false) (none,true) ∧
    (∀ i t, |w.oldSlot z i t - w.cutSlot z i (w.rest t)| ≤ 2*R.r^4)

def growthMarginals : GrowthRule := fun R _ =>
  ∀ w : GrowthInput R, ∀ z, w.times z ∈ w.weak → ∀ i : Fin w.h, ∀ a : ℕ,
    w.ev z (fun t => |w.charge z i t/R.W|^a) =
      Path.replicaMoment R.D ((w.times z).1 i) R.W a

def growthSlotMoments : GrowthRule := fun {p} {N} R _ =>
  ∀ w : GrowthInput R, ∀ᵐ z ∂ R.χ, ∀ i : Fin w.h,
    ∀ a : ℕ, 2 ≤ a → ((2*a:ℕ):ℝ) ≤ (root N)⁻¹ →
    w.ev z (fun t => |w.oldSlot z i t|^a) ≤ (GrowthInput.num (p := p) a)^a ∧
    (∫ t, |w.newSlot z i t|^a ∂physicalLaw R.D) ≤ (GrowthInput.num (p := p) a)^a

def growthProducts : GrowthRule := fun {p} {_} R _ =>
  ∀ w : GrowthInput R, ∀ᵐ z ∂ R.χ, ∀ i l : ℕ, i ≤ l → l ≤ w.h →
    let f := fun t => ∏ j ∈ w.range i l, w.oldSlot z j t
    let U := GrowthInput.num (p := p) w.degree
    |w.ev z f| ≤ U^(l-i) ∧ w.ev z (fun t => (f t)^2) ≤ (U^(l-i))^2

def growthCoefficients : GrowthRule := fun R k =>
  ∀ w : GrowthInput R, ∀ᵐ z ∂ R.χ,
    (∑ i, |w.coeff z i|) ≤ R.price k ∧
    w.ev z (fun t => (w.full z t)^2) ≤ R.price k ∧
    (∀ t, |w.cut z t| ≤ R.price k * R.L^w.h) ∧
    (∀ t, |w.full z t| ≤ R.price k * ∏ i, (1+|w.charge z i t/R.W|))

def growthBlocks : GrowthRule := growthBoth (growthBoth growthExpansion growthChart)
  (growthBoth growthInvariant (growthBoth growthSlotMoments growthCoefficients))

def GrowthExpansionStatement : Prop := GrowthReady growthExpansion
def GrowthChartStatement : Prop :=
  OrderedTraceStatement → GrowthNext (growthBoth growthBase growthExpansion) growthChart
def GrowthInvariantStatement : Prop :=
  GrowthNext (growthBoth growthBase growthExpansion) growthInvariant
def GrowthMarginalsStatement : Prop :=
  SpineReadoutStatement → JointSlotsStatement → GrowthNext growthBase growthMarginals
def GrowthSlotMomentsStatement : Prop :=
  GrowthNext (growthBoth growthBase growthMarginals) growthSlotMoments
def GrowthProductsStatement : Prop :=
  GrowthNext (growthBoth growthBase growthSlotMoments) growthProducts
def GrowthCoefficientsStatement : Prop :=
  GrowthNext (growthBoth growthBase (growthBoth growthExpansion growthProducts)) growthCoefficients

def GrowthBlocksStatement : Prop := ExpandStatement → JointErrorsStatement → GrowthReady growthBlocks

end
end SKSharp
