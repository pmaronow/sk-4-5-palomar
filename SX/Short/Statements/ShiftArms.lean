module
public import SX.Short.Statements.ShiftFrame

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine

open History SKSharp.Path Thermal
open scoped InnerProductSpace

namespace ShortRun
variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
variable (u : ShortRun x Z) (f : ShortFrame x) (w : Word)

abbrev Net := Spine (Twig.Label (u.len w))

def sideRead (z : Z) (S : u.Net w) (g : Point x.D → SideOutcome x.D.N S → ℝ) :=
  ∫ ω, ∫ y, u.centered f w z (fun o => S.readSide y (.inl o)) * g ω y
    ∂S.trialSideKernel x.D ω ∂law x.D

def sideSlope (z : Z) (S : u.Net w) (j : Twig.Label (u.len w)) (ω : Point x.D)
    (y : SideOutcome x.D.N S) :=
  terminalIncrement x.D (u.lo w z) (u.hi w z) (ω,S.readSide y j)

def dirCost (z : Z) (S : u.Net w) (j : Twig.Label (u.len w)) :=
  ∫ ω, ∫ y, |u.centered f w z (fun o => S.readSide y (.inl o))| * (u.sideSlope w z S j ω y)^2
    ∂S.trialSideKernel x.D ω ∂law x.D

def PriorCost (z : Z) (X : ℝ) :=
  ∃ (a : Twig.Arm (u.len w)) (K : Twig.Weight x.D (u.len w)),
    Twig.PastLaw x.D a (u.past w z) K ∧
    ∃ j : Bool, X = Twig.integrated K (fun ω y =>
      |u.centered f w z (Twig.lifted y)| *
        ⟪unitSpin x.D (y.2 j), Path.x x.D (u.hi w z) ω - Path.x x.D (u.lo w z) ω⟫_ℝ^2)

def Prefix (z : Z) (S : u.Net w) :=
  ∀ᵐ ω ∂law x.D, rawPrefixRead x.D S (fun g => |u.centered f w z g|) ω = u.side f w z ω

variable (d : ShortShiftDiagram (u.len w)) (R : ShortRoute (u.len w))

def sides (e : d.Fork R) (z : Z) (σ : Times) :=
  e.S.retimeClocks (d.c.clock (u.upper w false z) σ)

def Retains (z : Z) (σ : Times) (S : u.Net w) (j : Twig.Label (u.len w)) :=
  u.PriorCost f w z (u.dirCost f w z S j) ∨
  ∃ t ∈ R.freeSlots, exteriorDeparture 0 S j = σ t ∧
    u.dirCost f w z S j = u.early f w (σ t) z

def Pruned : Prop :=
  ∀ (d : ShortShiftDiagram (u.len w)) R, d.regular R → ∀ e : d.Fork R,
    SlotsAE (freeMeasure x.D) (fun σ => ∀ᵐ z ∂u.χ, u.outside w d.c R z σ →
      let S := u.sides w d R e z σ
      u.Prefix f w z S ∧
      ∀ i ∈ Finset.range 2, ∀ r j, OutsideOne e.S e.T i r j → u.Retains f w R z σ S j)
      R.freeSlots id

def TwoPrior : Prop :=
  ∀ (d : ShortShiftDiagram (u.len w)) R, d.regular R → ∀ (e : d.Fork R) r s, r ≠ s →
  ∀ j l, OutsideOne e.S e.T d.i r j → OutsideOne e.S e.T d.j s l →
    SlotsAE (freeMeasure x.D) (fun σ => ∀ᵐ z ∂u.χ, u.outside w d.c R z σ →
      let S := u.sides w d R e z σ
      u.frozen f w d.c R z σ = u.scalar f w d.c R true z σ *
        u.sideRead f w z S (fun ω y =>
          u.sideSlope w z S j ω y * u.sideSlope w z S l ω y)) R.freeSlots id

def Available (z : Z) (L : List Level) (σ : Times) (S : u.Net w) (j : Twig.Label (u.len w)) :=
  u.PriorCost f w z (u.dirCost f w z S j) ∨
    ∃ t ∈ R.freeSlots.diff L, u.dirCost f w z S j = u.early f w (σ t) z

def MixedChart (k : ℕ) (z : Z) (σ : Times) (t a b : Level) :=
  let X := u.piece f w d R z [t] σ
  X = 0 ∨ ∃ (S : u.Net w) (j : Twig.Label (u.len w)) (l : Level) (g : Level → ℝ),
    u.Prefix f w z S ∧ u.Available f w R z [t] σ S j ∧
    (l = a ∨ l = u.hi w z) ∧ u.hi w z ≤ l ∧ l ≤ b ∧
    Moving.Change (upperClock f) (Sides.price w.length k) g ∧
    X = u.sideRead f w z S (fun ω y => u.sideSlope w z S j ω y *
      ∫ q in Ioc l b, g q * u.forecast f w z q ω ∂x.future)

def MixedCharts (k : ℕ) :=
  ∀ (d : ShortShiftDiagram (u.len w)) R, d.regular R → ∀ e : d.Fork R, e.mixed →
    ∃ t ∈ R.freeSlots, SlotsAE (freeMeasure x.D) (fun σ =>
      ∃ a b, ∀ᵐ z ∂u.χ, u.MixedChart f w d R k z σ t a b) (R.freeSlots.diff [t]) id

def BoxChart (k : ℕ) (z : Z) (σ : Times) (t v a b c l : Level) :=
  let X := u.piece f w d R z [t,v] σ
  X = 0 ∨ ∃ (S : u.Net w) (i j : Level) (g : Level → Level → ℝ),
    u.Prefix f w z S ∧
    (i = a ∨ i = u.hi w z) ∧ u.hi w z ≤ i ∧ i ≤ b ∧
    (j = c ∨ j = u.hi w z) ∧ u.hi w z ≤ j ∧ j ≤ l ∧
    Moving.Rectangle (upperClock f) (upperClock f) (Sides.price w.length k) g ∧
    X = Moving.bothLater (show 2 ≤ x.D.N by rw [f.size]; have := f.hm; omega)
      f.ht.1 x.future (u.lo w z) (u.hi w z) i b j l g
      (fun ω => rawPrefixRead x.D S (u.centered f w z) ω)

def BoxCharts (k : ℕ) :=
  ∀ (d : ShortShiftDiagram (u.len w)) R, d.regular R → ∀ e : d.Fork R, e.both →
    ∃ t ∈ R.freeSlots, ∃ v ∈ R.freeSlots, t ≠ v ∧
      SlotsAE (freeMeasure x.D) (fun σ =>
        ∃ a b c l, ∀ᵐ z ∂u.χ, u.BoxChart f w d R k z σ t v a b c l)
        (R.freeSlots.diff [t,v]) id

end ShortRun

def shortShiftPruned : ShortRule := fun u f w _ => u.Pruned f w
def shortShiftTwoPrior : ShortRule := fun u f w _ => u.TwoPrior f w
def shortShiftMixed : ShortRule := fun u f w k => u.MixedCharts f w k
def shortShiftBox : ShortRule := fun u f w k => u.BoxCharts f w k
def shortShiftArmBase : ShortRule := shortAnd shortLocalRule shortShiftPruned

def ShortShiftPrunedStatement : Prop := ShortThen shortLocalRule shortShiftPruned
def ShortShiftTwoPriorStatement : Prop := ShortThen shortLocalRule shortShiftTwoPrior
def ShortShiftPriorPayStatement : Prop :=
  ShortPanelCountStatement → ShortThen (shortAnd shortShiftArmBase shortShiftTwoPrior)
    (shortShiftCase (fun e => e.prior))
def ShortShiftMixedPayStatement : Prop :=
  ShortThen (shortAnd shortLocalRule shortShiftMixed) (shortShiftCase (fun e => e.mixed))
def ShortShiftBoxPayStatement : Prop :=
  ShortThen (shortAnd shortLocalRule shortShiftBox) (shortShiftCase (fun e => e.both))

end
end SKSharp
