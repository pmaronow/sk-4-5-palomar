module

public import SX.Short.Tests.Growth
public import UShortTrialVariance
public import UShortActualWeightedHistory
public import EnergyThermalUpperConstants

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal Topology

namespace SKSharp
noncomputable section

open UpperFlank BudgetScale Heat Heat.CompactRow Heat.Spine Heat.Sites Heat.MarkedNames Cavity

structure GrowthSetup where
  T : Type
  meas : MeasurableSpace T
  β : ℝ
  hβ : 1 < β
  K : Constants β
  B : ℕ
  e : ℕ
  P : ℕ
  top : ℝ
  C : ℝ
  Cw : ℝ
  Q : ℝ
  Cv : ℝ
  htop : top ∈ Ioo (0:ℝ) 1
  hC : 1 ≤ C
  hCw : 1 ≤ Cw
  hQ : 1 ≤ Q
  hCv : 0 < Cv

instance (p : GrowthSetup) : MeasurableSpace p.T := p.meas

structure GrowthRow (p : GrowthSetup) (N : ℕ) where
  ρ : ℝ
  hρ : hardStart N ≤ ρ
  half : ρ ≤ 1/2
  O : Trial
  node : AtTimeSumNode N p.β ρ O
  ordinary : Ordinary O
  μ : Profile O.s
  pen : Penalized (atProfile O μ) (trialCenter O)
  cdf : CDFControls (atProfile O μ) p.top p.C (p.Cw*pressureWidth (atProfile O μ))
  small : p.Cw*pressureWidth (atProfile O μ) ≤ p.Q*(root N)^40
  floor : 16 ≤ (atProfile O μ).ρ/hardStart (atProfile O μ).N
  early : (atProfile O μ).ρ/hardStart (atProfile O μ).N ≤
    (radius (atProfile O μ).N)^(-(7/20:ℝ))
  short : (atProfile O μ).ρ/hardStart (atProfile O μ).N ≤ (ell N)^p.B
  i : ℕ
  high : ((atProfile O μ).ρ/hardStart (atProfile O μ).N)^(-(501/500:ℝ)) ≤
    bandValue (atProfile O μ).s i
  low : bandValue (atProfile O μ).s i ≤ 1
  U : Finset (ℝ × ℝ)
  geom : ShortBandGeometry O (atProfile O μ) p.top i p.K.far p.Cv U
  ζ : Measure Level
  ζfin : IsFiniteMeasure ζ
  sub : ζ ≤ earlyLongOriginal O (atProfile O μ) p.top i p.K.far U
  χ : Measure p.T
  χfin : IsFiniteMeasure χ
  x : p.T → ℝ
  q : p.T → Level
  list : ShortGrowthList ζ χ x q
    (UpperFlank.width (radius (atProfile O μ).N) ((atProfile O μ).ρ/hardStart (atProfile O μ).N))
  m : ℕ
  depth : m ≤ shortResponseDepth (atProfile O μ).N + 1

variable {p : GrowthSetup} {N : ℕ} (R : GrowthRow p N)

namespace GrowthRow
abbrev D := atProfile R.O R.μ
abbrev r := radius R.D.N
abbrev A := R.D.ρ/hardStart R.D.N
abbrev W := UpperFlank.width R.r R.A
abbrev H := rankWidth R.r R.A
abbrev M := clockMass R.D.N R.D.β R.D.ρ
abbrev v := bandValue R.D.s R.i
abbrev L := (ell R.D.N)^32
abbrev ν := baseBand R.O R.D p.top R.A R.i
abbrev price (k : ℕ) := Sides.price R.m k
abbrev mark (a : Option ℝ) := rankHistoryMark R.ζ R.x R.q a
abbrev active (a : Option ℝ) := rankHistoryActive R.ζ R.x R.χ a
abbrev order := 2*(p.e+1)*(R.m+2)
abbrev tailOrder := ⌈(ell R.D.N)^3⌉₊
end GrowthRow

structure GrowthInput where
  seed : ℕ
  clipped : Bool
  centered : Bool
  kind : seed = 1 ∨ (seed = 2 ∧ clipped = true)
  u : Fin (R.m+seed) → Option ℝ
  a : Option ℝ
  active : ∀ i, R.active (u i)
  current : R.active a
  start : ∀ i, i.val = 0 → u i = none
  mixed : ∀ i, seed = 2 → i.val = 1 → u i = none ∨ u i = some 0
  domain : ∀ᵐ z ∂ R.χ, ((fun i => R.mark (u i) z), R.mark a z) ∈
    jointDomain R.D (R.m+seed) (· ≤ ·)
  n : ℕ
  hn : 0 < n
  hN : R.D.N = n+1
  ht : R.D.ρ ∈ Ioo (0:ℝ) 1
  hc : WeakClock R.D

namespace GrowthInput
variable {R} (w : GrowthInput R)
abbrev h := R.m+w.seed
abbrev times (z : p.T) : JointTimes w.h := ((fun i => R.mark (w.u i) z), R.mark w.a z)
abbrev weak := jointDomain R.D w.h (· ≤ ·)
abbrev strict := jointDomain R.D w.h (· < ·)
abbrev Q := ofTrial R.D w.hn w.ht w.hc
abbrev view (z : p.T) :=
  shortGrowthViews R.D w.ht.1 (w.times z) w.n w.seed w.clipped w.centered R.H R.W R.L
abbrev full (z : p.T) := (w.view z).1
abbrev cut (z : p.T) := (w.view z).2.1
abbrev planted (z : p.T) := (w.view z).2.2
abbrev castFull (z : p.T) : JointTest w.h (w.n+1) :=
  fun t => w.full z (castConfiguration w.hN.symm ∘ t)
abbrev zero (z : p.T) : Sample R.D → ℝ :=
  if w.times z ∈ w.weak then w.planted z else fun _ => 0
abbrev law (y : JointTimes w.h) (g : JointTest w.h R.D.N) :=
  jointExpect R.D w.ht.1 (jointTree y) g
abbrev ev (z : p.T) := w.law (w.times z)
abbrev scale := if w.seed = 2 then R.H*R.W else if w.clipped then R.H else R.W
end GrowthInput

abbrev GrowthRule := {p : GrowthSetup} → {N : ℕ} → GrowthRow p N → ℕ → Prop

def GrowthReady (F : GrowthRule) : Prop :=
  ∀ p : GrowthSetup, ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ R : GrowthRow p N, F R k

def GrowthNext (F G : GrowthRule) : Prop :=
  ∀ (p : GrowthSetup) (j : ℕ), ∀ᶠ k : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
    ∀ R : GrowthRow p N, F R j → G R k

def growthBoth (F G : GrowthRule) : GrowthRule := fun R k => F R k ∧ G R k

def growthScales : GrowthRule := fun {p} {N} R _ =>
  2 ≤ N ∧ R.D.N = N ∧ R.D.β = p.β ∧ R.D.ρ = R.ρ ∧ MomentTrial R.D ∧
  0 < R.r ∧ R.r ≤ 1 ∧ 1 ≤ R.A ∧ 0 < R.v ∧ 0 < R.H ∧ R.H ≤ R.W ∧ 0 < R.M ∧
  R.M = p.β^2*R.A/R.r^3 ∧ pressureWidth R.D ≤ p.Cw*pressureWidth R.D ∧
  WeakClock R.D ∧ VarianceClockMassTransport R.D ∧
  (∀ y, freeMeasure R.D {y} = 0) ∧ cdf R.D 0 = R.D.s ∧
  ContinuousOn (cdf R.D) (Icc (0:ℝ) 1)

def growthRanks : GrowthRule := fun {p} {_} R _ =>
  IsFiniteMeasure R.ν ∧ R.ν ≤ fineMeasure R.O R.D R.v ∧
  (∀ᵐ y ∂ R.ν, y ∈ closedBand R.D p.top R.A R.v) ∧
  R.ζ ≤ trimmedMeasure R.ν R.W (R.W/flankFactor R.A R.v) ∧
  R.ζ ≤ freeMeasure R.D ∧ (∀ᵐ y ∂ R.ζ, y ∈ pinCarrier R.D R.v) ∧
  R.χ.real univ ≤ 1 ∧ R.χ.real univ ≤ 2*R.v ∧
  ∀ a, R.active a → Measurable (R.mark a) ∧ R.χ.map (R.mark a) ≤ R.ζ

def growthOrders : GrowthRule := fun {p} {N} R _ =>
  let a := R.order
  2 ≤ a ∧ Even a ∧ 2*a ≤ 8*(p.e+1)*(R.m+1) ∧
  (R.m:ℝ)+1 ≤ 6*(ell N)^(1/3:ℝ) ∧
  2 ≤ R.tailOrder ∧ 2 ≤ R.L ∧
  ((20*a+2*R.tailOrder+16384:ℕ):ℝ) ≤ (root N)⁻¹

def growthMoments : GrowthRule := fun {p} {N} R _ =>
  ∀ a, R.active a → ∀ᵐ z ∂ R.χ, ∀ l : ℕ, 2 ≤ l → ((2*l:ℕ):ℝ) ≤ (root N)⁻¹ →
    let D := R.D
    let y := R.mark a z
    let C := UpperFlank.momentConstant p.top p.C * (l:ℝ)^7
    Path.replicaMoment D y R.W l ≤ C^l ∧
    (∫ v, |rawPlanted D y v/R.W|^l ∂physicalLaw D) ≤ C^l

def growthBase : GrowthRule := growthBoth (growthBoth growthScales growthRanks)
  (growthBoth growthOrders growthMoments)

def GrowthScalesStatement : Prop := GrowthReady growthScales

def GrowthRanksStatement : Prop := GrowthNext growthScales growthRanks

def GrowthOrdersStatement : Prop := GrowthNext growthScales growthOrders

def GrowthMomentsStatement : Prop :=
  GrowthNext (growthBoth growthScales growthRanks) growthMoments

def GrowthBaseStatement : Prop := GrowthReady growthBase

end
end SKSharp
