module
public import SX.Lower.Statements.Costs
@[expose] public section
open MeasureTheory Filter Set SKUpper
open scoped Classical
namespace SKSharp.Low
noncomputable section

namespace Sample
variable {P : Parameters} (X : Sample P)

def meanRemainder (x : ℝ) := clockError X.D x - blend X.D * X.r * X.Z [] x

def cap (j C : ℕ) := X.r * (Sides.price j C * (X.r^2 + X.W))

def balance (s : History.Word) := History.balance X.D X.r X.Z s.length s (X.slot (row s) 1)
def moving (s : History.Word) := History.moving X.D X.r X.Z s.length s (X.slot (row s) 1)

def Mean (C : ℕ) :=
  ∃ a : Fin X.m → ℝ,
    (∀ i ∈ X.S, IntegrableOn (fun x => clockError X.D x - a i - blend X.D * X.r * X.Z [] x)
      (X.cell i)) ∧
    (∑ i ∈ X.S, cellAbs (X.t i) X.L
      (fun x => clockError X.D x - a i - blend X.D * X.r * X.Z [] x)) ≤ 2^C * X.r^3

def Split (C : ℕ) :=
  ∀ s : History.Word, s.length < X.d →
    ∃ U V, History.Paid X.t X.L X.S (History.increment (X.balance s)) U ∧
      History.Paid X.t X.L X.S (X.moving s) V ∧ U+V ≤ X.cap s.length C

end Sample

def SeedReadoutStatement : Prop :=
  Inputs → ∀ P, Along P fun X => ∀ x ∈ X.region,
    X.obs [] false x = expectedSelfOverlap X.D (X.mark [] false x) ∧
    X.obs [] false x - imageGamma X.D (varianceMap X.D (X.mark [] false x)) = clockError X.D x

def RowSlotsStatement : Prop :=
  ∀ P, Along P fun X =>
    ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
      X.slot s 0 e x = imageGamma X.D (varianceMap X.D (X.mark s e x)) * X.Y s e x ∧
      (s = [] → X.slot s 1 e x = 0) ∧
      X.slot s 2 e x = blend X.D * imageMultiplier X.D (varianceMap X.D (X.mark s e x)) *
        (X.obs s e x - expectedSelfOverlap X.D (X.mark s e x) * X.Y s e x) ∧
      X.slot s 7 e x = 0

def IdentitiesStatement : Prop :=
  ∀ P, Along P fun X =>
    (∀ x ∈ X.region, X.meanRemainder x = X.total [] false x) ∧
    ∀ s : History.Word, s.length < X.d → ∀ e x, x ∈ X.region →
      X.balance s e x = X.left (row s) e x - X.total (row s) e x

def MeanStatement : Prop := Uniform Sample.Mean
def BalanceStatement : Prop := Uniform fun X C => ∀ s : History.Word, s.length < X.d →
  Bill X.χ (History.increment (X.balance s)) (X.cap s.length C)
def SplitStatement : Prop := Uniform Sample.Split
def RowsStatement : Prop := Uniform fun X C =>
  ∃ a, LowerSplitRows X.D X.t X.L X.r X.S a X.Z C X.d

end
end SKSharp.Low
