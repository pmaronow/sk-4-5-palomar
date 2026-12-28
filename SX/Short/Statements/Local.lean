module
public import SX.Short.Statements.Charges
public import SX.Short.Statements.GrowthBlocks

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

open Heat Heat.Sites Heat.MarkedNames History Cavity QuantitativePaper QuantitativeFollowup

abbrev ShortRule := ∀ {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z], ShortRun x Z → ShortFrame x → Word → ℕ → Prop

def ShortThen (P Q : ShortRule) : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (s : ShortScope) (a : ℕ),
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n, (k:ℝ) ≤ x.A →
    ∀ u : ShortRun x Z, u.Valid → ∀ (f : ShortFrame x) (w : Word), w.length ≤ x.d →
      P u f w a → Q u f w k

def shortAnd (P Q : ShortRule) : ShortRule := fun u f w k => P u f w k ∧ Q u f w k

namespace ShortRun
variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z)

def Local (f : ShortFrame x) (w : Word) (a : ℕ) :=
  u.Marks w ∧ u.Stage w ∧ u.HistoryLaw f w ∧
  (∀ y, AEStronglyMeasurable (fun z => u.centered f w z y) u.χ) ∧
  (∀ᵐ z ∂u.χ, shortTwigTest x.D (u.past w z) (u.centered f w z) w.length a x.W u.S u.Θ) ∧
  (∀ b, ∀ᵐ z ∂u.χ,
    let t := u.upper w b z
    let G := u.centered f w z
    jointExpect x.D f.ht.1 (jointTree t) (fun y => (G y)^4) ≤ Sides.price w.length a ∧
    Path.replicaMoment x.D t.2 x.W 4 ≤ Sides.price w.length a)

def avg (f : ShortFrame x) (w : Word) (b : Bool) (z : Z) :=
  jointSideAverage x.D (u.upper w b z) (fun y => |u.centered f w z y|)

def prefixSq (f : ShortFrame x) (w : Word) (b : Bool) (z : Z) :=
  ∫ ω, jointSideAverage x.D (u.upper w b z) (u.centered f w z) ω *
    (centeredSelf x.D (u.p w.length b z) ω)^2 ∂Path.law x.D

def principal (f : ShortFrame x) (w : Word) (b : Bool) (z : Z) :=
  (blend x.D)^2/2 * rightCurvature x.D (varianceMap x.D (u.p w.length b z)) * u.prefixSq f w b z

def noise (f : ShortFrame x) (w : Word) (b : Bool) (z : Z) :=
  let p := u.p w.length b z
  ∫ ω, u.avg f w b z ω * (Energy.V x.D p ω +
    2*Path.covarianceForm x.D p (Path.x x.D p ω) ω) ∂Path.law x.D

def Lift (f : ShortFrame x) (w : Word) (k : ℕ) :=
  ∀ b, Energy.WordThermalPrice x.D u.χ (u.p w.length b) (u.avg f w b)
    (Sides.price w.length k*x.A^13/x.M)

def CavityBounds (f : ShortFrame x) (w : Word) (k : ℕ) :=
  ∀ b, u.Cost (u.rest f w b)
    (Sides.price w.length k*(x.r^4+x.r^(1/50:ℝ)/x.M))

def SecondLimit (f : ShortFrame x) (w : Word) (k : ℕ) :=
  ∀ b, AEStronglyMeasurable (u.Two f w b) u.χ ∧
    ∀ᵐ z ∂u.χ, |u.Two f w b z-u.principal f w b z| ≤ Sides.price w.length k*u.noise f w b z

def LowMoments (f : ShortFrame x) (w : Word) (k : ℕ) :=
  ∀ b, u.Cost (u.moment f w b) (Sides.price w.length k*x.W) ∧
    u.Cost (u.prefixSq f w b) (Sides.price w.length k*x.W^2)

def Multiplier (w : Word) :=
  ∀ b, let p := u.p w.length b
       AEStronglyMeasurable (multiplierGap x.D ∘ p) u.χ ∧
       AEStronglyMeasurable (oneSpinGap x.D ∘ p) u.χ ∧
       ∀ᵐ z ∂u.χ, |multiplierGap x.D (p z)| ≤ 4*x.D.ρ*(shortDyadic u.j)^2 ∧
         |multiplierGap x.D (p z)-oneSpinGap x.D (p z)| ≤ 2*(shortDyadic u.j)^2/x.D.N ∧
         |rightCurvature x.D (varianceMap x.D (p z))| ≤ x.ceiling u.j

end ShortRun

def shortLocalRule : ShortRule := fun u f w k => u.Local f w k
def shortLiftRule : ShortRule := fun u f w k => u.Lift f w k
def shortCutRule : ShortRule := fun u f w k => u.CavityBounds f w k
def shortLowRule : ShortRule := fun u f w k => u.LowMoments f w k
def shortLimitRule : ShortRule := fun u f w k => u.SecondLimit f w k
def shortMultiplierRule : ShortRule := fun u _ w _ => u.Multiplier w

def ShortLocalStatement : Prop :=
  GrowthBlocksStatement → ShortInputs → ShortMarksStatement → ShortStageStatement → ShortHistoryLawStatement →
    ShortAlong shortLocalRule

def ShortLiftStatement : Prop := ShortInputs → ShortThen shortLocalRule shortLiftRule

def ShortSiteStatement : Prop := ShortInputs → ShortThen shortLocalRule shortCutRule

def ShortSecondLimitStatement : Prop := ShortInputs → ShortThen shortLocalRule shortLimitRule

def ShortLowMomentsStatement : Prop := ShortInputs → ShortThen shortLocalRule shortLowRule

def ShortMultiplierStatement : Prop :=
  NormalizeStatement → ShortThen shortLocalRule shortMultiplierRule

def shortLeftRule : ShortRule := fun u f w k => ∀ b, u.Cost (u.left f w b) (u.unscaled k w.length)
def shortFixRule : ShortRule := fun u f w k => ∀ b, u.Cost (u.correction f w b) (u.unscaled k w.length/8)
def shortTwoRule : ShortRule := fun u f w k => ∀ b, u.Cost (u.Two f w b) (u.unscaled k w.length)
def shortRestRule : ShortRule := fun u f w k => ∀ b, u.Cost (u.rest f w b) (u.unscaled k w.length/8)

def ShortLeftPayStatement : Prop :=
  ShortThen (shortAnd shortLowRule shortMultiplierRule) (shortAnd shortLeftRule shortFixRule)

def ShortSecondPayStatement : Prop :=
  ShortThen (shortAnd (shortAnd shortLowRule shortMultiplierRule) (shortAnd shortLimitRule shortLiftRule))
    shortTwoRule

def ShortRestPayStatement : Prop := ShortThen shortCutRule shortRestRule

def ShortLocalPricesStatement : Prop :=
  ShortInputs → ShortAlong shortLocalRule ∧ ShortAlong shortLiftRule ∧
    ShortAlong shortLeftRule ∧ ShortAlong shortTwoRule ∧ ShortAlong shortFixRule ∧ ShortAlong shortRestRule

end
end SKSharp
