module

public import SX.Short.Statements.MeanCore
public import SitesFrameFifth

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical
namespace SKSharp
noncomputable section
open UpperFlank BudgetScale History Heat Heat.MarkedNames Heat.Placement Heat.Sites Cavity
open Heat.CompactShape Heat.Cubic Heat.Spine SKSharp.Path Thermal

namespace Mean

variable {s n} {x : ShortCase s n}

def setup (s : ShortScope) : GrowthSetup :=
  ⟨Level,inferInstance,s.β,s.beta,s.K,s.B,0,0,s.top,s.C,s.Cw,s.Q,s.Cv,
    s.interior,s.c,s.cw,s.q,s.cv⟩

def row (y : Slice x) (h : (x.meanRun y.ζ y.j).Valid) : GrowthRow (setup s) n :=
  ⟨x.ρ,x.hρ,x.ht,x.O,x.time,x.ordinary,x.μ,x.penalty,x.controls,x.delta,x.geometry.1,
    (by simpa only [atProfile,x.time.1] using x.cap),x.poly,x.i,x.high,x.band,x.U,x.geometry,y.ζ,h.finite,y.caps.sub,
    y.μ,h.listFinite,retainedRank y.ζ,id,h.growth,0,Nat.zero_le _⟩

abbrev eighth (x : ShortCase s n) := (GrowthInput.num (p := setup s) 8 * x.W)^8
def trunc (x : ShortCase s n) : Prop :=
  ∃ δ : ℝ, 0 ≤ δ ∧ HasTail x.D δ (x.r^20) ∧
    markThreshold x.D δ ≤ x.r^(3/100:ℝ) ∧ priceTail x.D 1 0 (x.r^20) ≤ x.r^19 ∧
    unweightedPaid x.D (eighth x) ≤ x.r^(-(1/400:ℝ))/x.M

def frame (x : ShortCase s n) (p : Level) : Prop :=
  PairFrame x.D (Measure.dirac ()) (fun _ => jointTree (chart p))
    (fun _ : Unit => (none,false)) (fun _ : Unit => (none,true))
    (fun _ _ => p) 3 (eighth x)

def fifthCap (x : ShortCase s n) :=
  frameFactor 3 * (x.r^(11/400:ℝ)/x.M + x.r^19)

def restoreCap (x : ShortCase s n) (a : ℕ) :=
  (2:ℝ)^a * (5 * fifthCap x + s.β^2/(x.D.N:ℝ))

def GrowthStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (y : Slice x) (h : (x.meanRun y.ζ y.j).Valid) (a : ℕ),
    growthBase (row y h) a → ∀ᵐ p ∂y.μ, replicaMoment x.D p 1 8 ≤ eighth x

def FrameStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x), ∀ p ∈ carrier x,
    Strict f p → replicaMoment x.D p 1 8 ≤ eighth x → frame x p

def FifthStatement : Prop :=
  ∀ {s n} {x : ShortCase s n} (f : ShortFrame x), trunc x → ∀ p, frame x p →
    ∀ i : ℕ, singlePrice x.D f.Q (fun _ => 1) (jointTree (chart p)) i 5 ≤ fifthCap x

def SiteStatement : Prop :=
  PhysicalNormalizationStatement → ∀ {s n} {x : ShortCase s n} (f : ShortFrame x),
    ∀ p ∈ carrier x, Strict f p →
    siteError f.Q x.D.profile.val (fun _ : JointName 0 → Configuration f.m => 1)
      (fun _ : JointName 0 → Configuration (f.m+1) => 1) (jointTree (chart p)) ≤
        s.β^2/(x.D.N:ℝ)

def RestoreStatement : Prop :=
  SiteStatement → PhysicalNormalizationStatement → JointGrowthStatement →
  ∀ s : ShortScope, ∃ a : ℕ, ∀ {n} {x : ShortCase s n} (f : ShortFrame x),
    ∀ p ∈ carrier x, Strict f p →
    (∀ i, singlePrice x.D f.Q (fun _ => 1) (jointTree (chart p)) i 5 ≤ fifthCap x) →
    |f.meanRest p| ≤ restoreCap x a

def RestoreRateStatement : Prop :=
  ∀ (s : ShortScope) (a : ℕ), ∀ᶠ k : ℕ in atTop, ∀ n, ∀ x : ShortCase s n,
    0 ≤ restoreCap x a ∧ restoreCap x a ≤ cash x k

def RestStatement : Prop :=
  ShortInputs → ShortFrequently (fun x f k => ∀ y : Slice x, ShortBill y.μ f.meanRest (cash x k))

end Mean

end
end SKSharp
