module
public import SX.Short.Statements.MovingKernel

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp
noncomputable section

open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale History

abbrev Motion := ∀ {s : ShortScope} {n : ℕ} {x : ShortCase s n} {Z : Type}
    [MeasurableSpace Z], ShortRun x Z → ShortFrame x → Word → ℕ → Prop

def motionBoth (F G : Motion) : Motion := fun u f w k => F u f w k ∧ G u f w k

def MotionStep (F G : Motion) : Prop :=
  ∀ (Z : Type) [MeasurableSpace Z] (s : ShortScope) (j : ℕ),
    ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop, ∀ x : ShortCase s n, (k:ℝ) ≤ x.A →
    ∀ u : ShortRun x Z, u.Valid → ∀ (f : ShortFrame x) (w : Word), w.length ≤ x.d →
      F u f w j → G u f w k

namespace Motion
variable {s n} {x : ShortCase s n} {Z : Type} [MeasurableSpace Z]
variable (u : ShortRun x Z) (f : ShortFrame x) (w : Word)

def band (x : ShortCase s n) :=
  (freeMeasure x.D).restrict {y | x.v ≤ cdf x.D y ∧ cdf x.D y ≤ 2*x.v}
def C (s : ShortScope) := 2*s.β^4+1
def weight (x : ShortCase s n) (y : Level) :=
  trialKernelJumpWeight x.D (blend x.D) y / C s
def cut (θ : ℝ) (z : Z) := fractionalLevel x.D x.geometry.2.1
  (u.p w.length false z) (u.p w.length true z) (kernelLevel θ)
def diff (z : Z) (θ : ℝ) :=
  f.T.slope (u.len w) ((u.past w z,cut u w θ z),u.raw f w z)-u.value f w z
def actual (z : Z) := jointSideAverage x.D (u.lower w z) (u.raw f w z)
def jump (θ : ℝ) (z : Z) :=
  ∫ y in Ioo (u.base w z) (cut u w θ z),
    trialKernelJumpWeight x.D (blend x.D) y *
      (∫ ω, actual u f w z ω * centeredSelf x.D y ω ∂Path.law x.D) ∂freeMeasure x.D
def planted (z : Z) : Sample x.D → ℝ :=
  if u.lower w z ∈ jointDomain x.D (u.len w) (· ≤ ·)
  then (shortGrowthViews x.D f.ht.1 (u.lower w z) f.m u.seed u.clip false
    x.H x.W ((ell x.D.N)^32)).2.2 else fun _ => 0
def rms (z : Z) : ℝ :=
  if u.lower w z ∈ jointDomain x.D (u.len w) (· ≤ ·)
  then Real.sqrt (jointExpect x.D f.ht.1 (jointTree (u.lower w z))
    (fun a => (u.raw f w z a)^2)) else 0
def cap (z : Z) :=
  let b := Real.sqrt (∫ p, (planted u f w z p)^2 ∂physicalLaw x.D)
  if b ≤ rms u f w z then 1 else rms u f w z / b
def row (z : Z) (p : Sample x.D) := cap u f w z * planted u f w z p
def scale := if w.length = 0 then u.S else 1
def rate := if w.length = 0 then (if u.mixed then x.W*x.A^(1/400:ℝ) else 1)
    else x.A^4/x.W
def F (z : Z) (p : Sample x.D) := scale u w * row u f w z p
def approx (θ : ℝ) (z : Z) :=
  C s*(∫ y in Ioo (u.base w z) (cut u w θ z), cutCovKernel (physicalLaw x.D)
    (centeredListTest (physicalLaw x.D) (F u f w))
    (fun y p => weight x y * rawPlanted x.D y p) (z,y) ∂band x)/scale u w
def span := upperTotalSpan x.r x.A u.j w.length
def D₀ (x : ShortCase s n) (k : ℕ) := 2*((k:ℝ)*x.W)^2
def C₀ (k : ℕ) := Sides.price w.length k * scale u w
def budget (k : ℕ) := shortDerivativePrice s.β x.r x.A x.v (C s) (0*span u w)
    (C₀ u w k) (Sides.price w.length k) (rate u w) 1 (u.χ.real univ) ((band x).real univ)
    (D₀ x k) u.j w.length

def charts : Motion := fun u _ w _ => u.Marks w ∧ u.Stage w

structure Geometry (k : ℕ) : Prop where
  base : u.χ.map (u.base w) ≤ freeMeasure x.D
  mass : u.χ.real univ ≤ 2
  bandMass : (band x).real univ ≤ 2*x.v
  carrier : ∀ᵐ y ∂band x, y ∈ pinCarrier x.D x.v
  rsmall : span u w ≤ x.r^(199/200:ℝ)
  weights : Measurable (weight x) ∧ ∀ y, |weight x y| ≤ 1
  square : (∫ y, ∫ p, (rawPlanted x.D y p)^2 ∂physicalLaw x.D ∂band x) ≤ D₀ x k
  measurable : ∀ θ, Measurable (cut u w θ)
  interval : ∀ᵐ z ∂u.χ, ∀ θ, let b := cut u w θ z
    u.base w z ≤ b ∧ b < 1 ∧
    (varianceMap x.D b:ℝ)-varianceMap x.D (u.base w z) ≤ span u w ∧
    cdf x.D b-cdf x.D (u.base w z) ≤ span u w ∧
    (freeMeasure x.D).restrict (Ioo (u.base w z) b) = (band x).restrict (Ioo (u.base w z) b)

structure Raw (k : ℕ) : Prop where
  ignores : ∀ᵐ z ∂u.χ, shortTieIgnores x.D (u.raw f w z)
  price : ∀ᵐ z ∂u.χ, rms u f w z ≤ Sides.price w.length k
  partition : ShortGrowthPartitionAt x.D u.χ (planted u f w) w.length u.seed k u.clip
  error : Moving.Majorant u.χ (fun z => ∫ p, (actual u f w z p - planted u f w z p)^2
      ∂physicalLaw x.D) (x.r^(24/25:ℝ))

structure Bounded (k : ℕ) : Prop where
  meas : Measurable (Function.uncurry (F u f w))
  bound : ∃ U : ℝ, 0 ≤ U ∧ ∀ z p, |F u f w z p| ≤ U
  price : ∀ᵐ z ∂u.χ, (∫ p, (centeredListTest (physicalLaw x.D) (F u f w) z p)^2
      ∂physicalLaw x.D) ≤ (C₀ u w k)^2
  partition : ShortGrowthPartitionAt x.D u.χ (row u f w) w.length u.seed k u.clip
  error : Moving.Majorant u.χ (fun z => ∫ p, (actual u f w z p - row u f w z p)^2
      ∂physicalLaw x.D) (4*x.r^(24/25:ℝ))

def geo : Motion := fun u _ w k => Geometry u w k
def raw : Motion := fun u f w k => Raw u f w k
def bounded : Motion := fun u f w k => Bounded u f w k

def regular : Motion := fun u f w _ =>
  Integrable (Function.uncurry (diff u f w))
    (u.χ.prod (volume.restrict (Ioc (0:ℝ) 1))) ∧
  (∀ θ, Integrable (fun z => diff u f w z θ) u.χ) ∧
  ∀ᵐ z ∂u.χ, u.moving f w z = ∫ θ in Ioc (0:ℝ) 1, diff u f w z θ

def smooth : Motion := fun {_} {_} {x} {_} [_] u f w _ =>
  ∀ θ, Moving.Majorant u.χ (fun z => |diff u f w z θ-jump u f w θ z|) (x.r^(23/10:ℝ))

def replace : Motion := fun {_} {_} {x} {_} [_] u f w _ =>
  ∀ θ, Moving.Majorant u.χ (fun z => |jump u f w θ z-approx u f w θ z|) (x.r^(23/10:ℝ))

def triangle : Motion := fun u f w k =>
  ∀ θ, u.Cost (approx u f w θ) (budget u w k/scale u w)

def paid : Motion := fun {_} {_} {x} {_} [_] u f w k =>
  ∀ θ, u.Cost (approx u f w θ) (u.scaled k w.length-2*x.r^(23/10:ℝ))

def initial : Motion := fun u f w k => w.length = 0 → paid u f w k
def later : Motion := fun u f w k => 0 < w.length → paid u f w k
def fraction : Motion := fun u f w k =>
  ∀ θ, u.Cost (fun z => diff u f w z θ) (u.scaled k w.length)

end Motion
end
end SKSharp
