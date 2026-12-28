module
public import SX.Short.Statements.Runs

@[expose] public section

open MeasureTheory Set Filter SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale

open Heat Heat.Sites Cavity History

namespace ShortRun
variable {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
variable (u : ShortRun x Z)

def Marks (w : Word) : Prop :=
  (∀ i, rankHistoryActive u.ζ u.o u.χ (u.offsets w i)) ∧
  rankHistoryActive u.ζ u.o u.χ (u.last w) ∧
  (∀ i, Measurable (fun z => u.past w z i)) ∧ Measurable (u.base w) ∧
  ∀ᵐ z ∂u.χ, u.lower w z ∈ jointDomain x.D (u.len w) (· ≤ ·) ∧
    (∃ i : Fin (u.len w), u.base w z = u.past w z i) ∧
    ∀ i, u.past w z i ≤ u.base w z

def Stage (w : Word) : Prop :=
  let m := w.length
  let h := upperShift x.r x.A m
  let p := u.p m false
  let v := u.p m true
  let R := upperTotalSpan x.r x.A u.j m
  (∀ b, Measurable (u.p m b) ∧ u.χ.map (u.p m b) ≤ u.ζ) ∧
  (∀ i a, u.offsets w i = some a → a ∈ Icc 0 (upperRankShift x.r x.A m/2)) ∧
  ∀ᵐ z ∂u.χ, h ≤ u.δ m z ∧ u.base w z < p z ∧ p z < v z ∧
    (∀ i, h ≤ fineDensity x.A x.v*((p z:ℝ)-u.past w z i) ∧ (v z:ℝ)-u.past w z i ≤ R) ∧
    (v z:ℝ)-u.q z ≤ R ∧ (varianceMap x.D (v z):ℝ)-varianceMap x.D (u.q z) ≤ R ∧
    cdf x.D (v z)-cdf x.D (u.q z) ≤ R ∧
    ∀ b, u.upper w b z ∈ jointDomain x.D (u.len w) (· ≤ ·)

def HistoryLaw (f : ShortFrame x) (w : Word) : Prop :=
  ∀ᵐ z ∂u.χ, shortTieIgnores x.D (u.raw f w z) ∧
    ∀ b, let t := u.upper w b z
         let G := u.centered f w z
         shortTieIgnores x.D G ∧ jointExpect x.D f.ht.1 (jointTree t) G = 0 ∧
         G = (shortGrowthViews x.D f.ht.1 t f.m u.seed u.clip true x.H x.W ((ell x.D.N)^32)).1

def Child (f : ShortFrame x) (w : Word) : Prop :=
  ∀ b, ∀ᵐ z ∂u.χ, let p := u.p w.length b z
    u.value f (b::w) z = f.T.slope (u.len w+1)
      ((shortTieAppend (u.upper w b z),p),shortTieChild x.D (u.centered f w z) p x.W)

def Boundary (f : ShortFrame x) (w : Word) : Prop :=
  ∀ b, ∀ᵐ z ∂u.χ, u.entry f w b z 0 = 0 ∧
    u.entry f w b z 2 = (1-oneSpinGap x.D (u.p w.length b z))*u.moment f w b z

def Step (f : ShortFrame x) (w : Word) : Prop :=
  ∀ᵐ z ∂u.χ, ShortTieStep x.D f.ht.1 f.hc f.T (u.past w z) (u.raw f w z) (u.base w z)
    (u.p w.length · z) (u.δ w.length z) x.W

def allowance (k : ℕ) (w : Word) (z : Z) :=
  u.unscaled k w.length + u.δ w.length z * u.scaled k w.length
def fraction (f : ShortFrame x) (k : ℕ) (w : Word) (z : Z) :=
  u.zeroDiff f w z / u.allowance k w z

def row (f : ShortFrame x) (k : ℕ) : ShortResponseValues Z where
  value := u.value f
  linear := fun w b z => u.entry f w b z 1
  zeroCurrent := fun w b z => u.entry f w b z 3 + u.refTerm f w z
  oneCurrent := fun w b z => u.entry f w b z 4
  twoCurrent := fun w b z => u.entry f w b z 5
  cubic := u.cubic f
  stationarityLeft := u.left f
  movingLinear := u.moving f
  zeroScaled := fun w z => u.scaled k w.length * u.fraction f k w z
  zeroUnscaled := fun w z => u.unscaled k w.length * u.fraction f k w z
  oneError := u.mixedError f

def Stationary (f : ShortFrame x) (w : Word) : Prop :=
  ∀ b, ∀ᵐ z ∂u.χ,
    u.left f w b z = u.entry f w b z 1+(u.entry f w b z 3 + u.refTerm f w z)+
      u.entry f w b z 4+u.entry f w b z 5+u.cubic f w b z

def One (f : ShortFrame x) (w : Word) : Prop :=
  ∀ b, ∀ᵐ z ∂u.χ,
    u.entry f w b z 4 = blend x.D*x.W*u.value f (b::w) z+u.mixedError f w b z

def Admissible (k : ℕ) (w : Word) : Prop :=
  Measurable (u.allowance k w) ∧ 0 ≤ u.scaled k w.length ∧ 0 < u.unscaled k w.length ∧
    ∀ᵐ z ∂u.χ, 0 < u.δ w.length z ∧ 0 < u.allowance k w z

def Eqns (f : ShortFrame x) (k : ℕ) :=
  ShortResponseEquation u.χ (u.row f k) u.δ (blend x.D) x.W x.d ∧
  ∀ m ≤ x.d, ∀ᵐ z ∂u.χ, upperShift x.r x.A m ≤ u.δ m z

def ZeroPrice (f : ShortFrame x) (w : Word) (k : ℕ) : Prop :=
  u.Cost ((u.row f k).zeroScaled w) (u.scaled k w.length) ∧
  u.Cost ((u.row f k).zeroUnscaled w) (u.unscaled k w.length)

def Two (f : ShortFrame x) (w : Word) (b : Bool) (z : Z) := u.entry f w b z 5

def Priced (f : ShortFrame x) (k : ℕ) (w : Word) :=
  let l := u.scaled k w.length
  let e := u.unscaled k w.length
  ShortResponsePrice u.χ (u.row f k) w l l e e e e e

def Terminal (f : ShortFrame x) (k : ℕ) :=
  (∀ w : Word, w.length ≤ x.d+1 → Integrable (u.value f w) u.χ) ∧
  (∀ w : Word, w.length = x.d+1 → listAbs u.χ (u.value f w) ≤ (2:ℝ)^(k*(x.d+2)^2)/2)

def Seed (_f : ShortFrame x) (k : ℕ) (a : Z → ℝ) :=
  ShortSeedPrice x.D u.ζ u.o u.χ a x.r x.A u.S u.Θ (4*k) u.j k x.d

end ShortRun

def ShortMarksStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z),
    u.Valid → ∀ w : Word, w.length ≤ x.d+1 → u.Marks w

def ShortStageStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z),
    u.Valid → ∀ w : Word, w.length ≤ x.d → u.Marks w → u.Stage w

def ShortHistoryLawStatement : Prop :=
  ExpandStatement → ∀ {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z),
    u.Valid → ∀ f w, u.Marks w → u.Stage w → u.HistoryLaw f w

def ShortChildStatement : Prop :=
  ExpandStatement → ∀ {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z),
    u.Valid → ∀ f w, u.Marks w → u.Stage w → u.HistoryLaw f w → u.Child f w

def ShortBoundaryStatement : Prop :=
  NormalizeStatement → ExpandStatement → ∀ {s n} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z] (u : ShortRun x Z), u.Valid → ∀ f w, u.Marks w → u.Stage w →
      u.HistoryLaw f w → u.Boundary f w

def ShortStepStatement : Prop :=
  MoveStatement → ∀ {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z),
    u.Valid → ∀ f w, u.Marks w → u.Stage w → u.HistoryLaw f w → u.Step f w

def ShortAdmissibleStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z),
    u.Valid → ∀ k w, u.Stage w → u.Admissible k w

def ShortStationaryStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z),
    ∀ f w, u.Boundary f w → u.Stationary f w

def ShortOneStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z),
    ∀ f w, u.Child f w → u.Step f w → u.One f w

def ShortEquationsStatement : Prop :=
  ShortInputs → ∀ {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z),
    u.Valid → ∀ f k, u.Eqns f k

def ShortTerminalStatement : Prop :=
  ShortInputs → ShortMarksStatement →
  ∀ (Z : Type) [MeasurableSpace Z] (s : ShortScope), ∀ᶠ k : ℕ in atTop,
  ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n, (k:ℝ) ≤ x.A →
  ∀ u : ShortRun x Z, u.Valid → ∀ f, u.Terminal f k

def ShortZeroStatement : Prop :=
  ShortInputs → ShortAlong (fun u f w k => u.ZeroPrice f w k)

def ShortLeftStatement : Prop :=
  ShortInputs → ShortAlong (fun u f w k => ∀ b, u.Cost (u.left f w b) (u.unscaled k w.length))

def ShortMixedStatement : Prop :=
  ShortInputs → ShortAlong (fun u f w k => ∀ b, u.Cost (u.mixedError f w b) (u.unscaled k w.length))

def ShortTwoStatement : Prop :=
  ShortInputs → ShortAlong (fun u f w k => ∀ b, u.Cost (u.Two f w b) (u.unscaled k w.length))

def ShortHigherStatement : Prop :=
  ShortInputs → ShortAlong (fun u f w k => ∀ b, u.Cost (u.cubic f w b) (u.unscaled k w.length))

def ShortPriceStatement : Prop :=
  ShortInputs → ShortAlong (fun u f w k => u.Priced f k w)

def ShortComplete {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z)
    (f : ShortFrame x) (k : ℕ) : Prop :=
  u.Eqns f k ∧ u.Terminal f k ∧ ∀ w : Word, w.length ≤ x.d → u.Priced f k w

def ShortCompleteStatement : Prop :=
  ShortInputs → ∀ (Z : Type) [MeasurableSpace Z] (s : ShortScope), ∀ᶠ k : ℕ in atTop,
  ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n, (k:ℝ) ≤ x.A →
  ∀ u : ShortRun x Z, u.Valid → ∀ f, ShortComplete u f k

def ShortSingleSeedStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u : ShortRun x Z),
    u.Valid → ∀ f k, ShortComplete u f k → u.Seed f k (u.value f [])

def ShortDifferenceSeedStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z] (u v : ShortRun x Z),
    u.Valid → v.Valid → u.ζ = v.ζ → u.χ = v.χ → u.o = v.o → u.j = v.j →
    u.mixed = true → v.mixed = true → ∀ f k, ShortComplete u f k → ShortComplete v f k →
    u.Seed f k (u.value f [] - v.value f [])

end
end SKSharp
