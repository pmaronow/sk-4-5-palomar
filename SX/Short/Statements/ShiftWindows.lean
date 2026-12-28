module
public import SX.Short.Statements.ShiftArms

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

variable (d : ShortShiftDiagram (u.len w)) (R : ShortRoute (u.len w))

def cutOK (a i b : Level) (z : Z) := (i = a ∨ i = u.hi w z) ∧ u.hi w z ≤ i ∧ i < b

def sameSide (z : Z) (L : List Level) (σ : Times) (j : Twig.Label (u.len w))
    (S : u.Net w) :=
  u.Prefix f w z S ∧ u.Available f w R z L σ S j

def lineOpen (z : Z) (σ : Times) (t l r : Level) :=
  ∀ q ∈ Ioo l r, u.outside w d.c R z (Function.update σ t q)

def rectOpen (z : Z) (σ : Times) (t v l r i j : Level) :=
  ∀ q ∈ Ioo l r, ∀ p ∈ Ioo i j, u.outside w d.c R z (pairTimes σ t v q p)

def Lines : Prop :=
  ∀ (d : ShortShiftDiagram (u.len w)) R, d.regular R → ∀ e : d.Fork R, e.mixed →
    ∃ t ∈ R.freeSlots, SlotsAE (freeMeasure x.D) (fun σ =>
      ∃ a r, ∀ᵐ z ∂u.χ,
        let X := u.piece f w d R z [t] σ
        X = 0 ∨ ∃ (S : u.Net w) (j : Twig.Label (u.len w)) (l : Level),
          u.sameSide f w R z [t] σ j S ∧ u.cutOK w a l r z ∧ u.lineOpen w d R z σ t l r ∧
          ∀ g : Level → ℝ, Measurable g →
            (∀ q ∈ Ioo l r, g q = u.scalar f w d.c R true z (Function.update σ t q)) →
            X = u.sideRead f w z S (fun ω y => u.sideSlope w z S j ω y *
              ∫ q in Ioc l r, g q * u.forecast f w z q ω ∂x.future))
      (R.freeSlots.diff [t]) id

def LineCoeff (k : ℕ) :=
  ∀ (d : ShortShiftDiagram (u.len w)) R, d.regular R →
    ∀ᵐ z ∂u.χ, ∀ σ, ∀ t ∈ R.freeSlots, ∀ l r, l < r → u.lineOpen w d R z σ t l r →
      ∃ g, Moving.Change (upperClock f) (Sides.price w.length k) g ∧
        ∀ q ∈ Ioo l r, g q = u.scalar f w d.c R true z (Function.update σ t q)

def distinctArms (e : d.Fork R) (t v : Level) :=
  ∃ i j, BothInside e.T d.i d.j i j ∧
    t = internalTime (e.T i) d.i ∧ v = internalTime (e.T j) d.j

def Boxes : Prop :=
  ∀ (d : ShortShiftDiagram (u.len w)) R, d.regular R → ∀ e : d.Fork R, e.both →
    ∃ t ∈ R.freeSlots, ∃ v ∈ R.freeSlots, t ≠ v ∧ distinctArms u w d R e t v ∧
      SlotsAE (freeMeasure x.D) (fun σ => ∃ a b c l, ∀ᵐ z ∂u.χ,
        let X := u.piece f w d R z [v,t] σ
        X = 0 ∨ ∃ (S : u.Net w) (i j : Level), u.Prefix f w z S ∧
          u.cutOK w a i b z ∧ u.cutOK w c j l z ∧ u.rectOpen w d R z σ t v i b j l ∧
          ∀ g : Level → Level → ℝ, Measurable (Function.uncurry g) →
            (∀ q ∈ Ioo i b, ∀ p ∈ Ioo j l, g q p = u.scalar f w d.c R true z (pairTimes σ t v q p)) →
            X = Moving.bothLater (show 2 ≤ x.D.N by rw [f.size]; have := f.hm; omega)
              f.ht.1 x.future (u.lo w z) (u.hi w z) i b j l g
              (fun ω => rawPrefixRead x.D S (u.centered f w z) ω))
        (R.freeSlots.diff [v,t]) id

def RectCoeff (k : ℕ) :=
  ∀ (d : ShortShiftDiagram (u.len w)) R, d.regular R → ∀ e : d.Fork R,
    ∀ᵐ z ∂u.χ, ∀ σ t v, t ∈ R.freeSlots → v ∈ R.freeSlots → t ≠ v →
    distinctArms u w d R e t v → ∀ i b j l, i < b → j < l →
    u.rectOpen w d R z σ t v i b j l →
      ∃ g, Moving.Rectangle (upperClock f) (upperClock f) (Sides.price w.length k) g ∧
        ∀ q ∈ Ioo i b, ∀ p ∈ Ioo j l, g q p = u.scalar f w d.c R true z (pairTimes σ t v q p)

end ShortRun

def shortShiftLines : ShortRule := fun u f w _ => u.Lines f w
def shortShiftBoxes : ShortRule := fun u f w _ => u.Boxes f w
def shortShiftLineCoeff : ShortRule := fun u f w k => u.LineCoeff f w k
def shortShiftRectCoeff : ShortRule := fun u f w k => u.RectCoeff f w k

def ShortShiftLinesStatement : Prop := ShortThen shortShiftArmBase shortShiftLines
def ShortShiftBoxesStatement : Prop := ShortThen shortShiftArmBase shortShiftBoxes
def ShortShiftLineCoeffStatement : Prop :=
  NormalizeStatement → ShortThen shortLocalRule shortShiftLineCoeff
def ShortShiftRectCoeffStatement : Prop :=
  NormalizeStatement → ShortThen shortLocalRule shortShiftRectCoeff
def ShortShiftMixChartStatement : Prop :=
  ShortThen (shortAnd shortShiftLines shortShiftLineCoeff) shortShiftMixed
def ShortShiftBoxChartStatement : Prop :=
  ShortThen (shortAnd shortShiftBoxes shortShiftRectCoeff) shortShiftBox

end
end SKSharp
