module
public import SX.Short.Statements.Ordered
public import SX.Short.Statements.Runs
public import SX.Short.Statements.TwigCore
public import UQExteriorEnvelope
public import UQGlobalThermal
public import UShortSeedTriangle

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical Topology

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank BudgetScale

open Heat.CompactShape Heat.Cubic Heat.Spine SKSharp.Path

abbrev ShortOrderedZ := Level × Level

structure ShortOrderedData (s : ShortScope) (n : ℕ) where
  x : ShortCase s n
  f : ShortFrame x
  π : Measure ShortOrderedZ
  pair : x.Pair π

def ShortOrderedAlong (P : ∀ {s n}, ShortOrderedData s n → ℕ → Prop) : Prop :=
  ∀ s : ShortScope, ∀ᶠ k : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∀ d : ShortOrderedData s n, (k:ℝ) ≤ d.x.A → P d k

def shortOrderedEnd (b : Bool) (z : ShortOrderedZ) : Level := if b then z.1 else z.2

def shortOrderedDiff (F : Bool → ShortOrderedZ → ℝ) (z : ShortOrderedZ) :=
  F false z - F true z

namespace ShortOrderedData
variable {s : ShortScope} {n : ℕ} (d : ShortOrderedData s n)
abbrev D := d.x.D
abbrev ν := freeMeasure d.D
abbrev χ := d.x.χ d.π
abbrev Q := CompactRow.ofTrial d.D d.f.hm d.f.ht d.f.hc
abbrev L := 1 + Real.log d.x.A
abbrev T (q : Level) := physicalThermalSquare d.D q
abbrev V (q : Level) := ∫ ω, centeredSelf d.D q ω ^ 2 ∂physicalLaw d.D
abbrev D₂ := ∫ q, replicaMoment d.D q 1 2 ∂d.ν
abbrev u (k : ℕ) := d.x.v/(k:ℝ)
abbrev W (k : ℕ) := k*d.L
abbrev J (k : ℕ) := (d.W k)^3 / Real.sqrt d.x.M
abbrev P (k : ℕ) := (d.W k)^4 / d.x.M
abbrev H := d.x.H
abbrev G (z : ShortOrderedZ) := shortTieClip d.D d.H z.2
abbrev time (b : Bool) (z : ShortOrderedZ) : JointTimes 1 := (![z.2],shortOrderedEnd b z)
abbrev y (b : Bool) (z : ShortOrderedZ) := (time b z,d.G z)
abbrev R (i : Fin 8) (b : Bool) (z : ShortOrderedZ) := d.f.T.terms 1 (d.y b z) i
abbrev X (b : Bool) (z : ShortOrderedZ) := clippedCovarianceAt d.D d.H (shortOrderedEnd b z) z.2
def correction (b : Bool) (z : ShortOrderedZ) :=
  (multiplierGap d.D (shortOrderedEnd b z)-oneSpinGap d.D (shortOrderedEnd b z))*d.X b z
def rest (b : Bool) (z : ShortOrderedZ) := d.X b z - ∑ i, d.R i b z
def gate (b : Bool) (z : ShortOrderedZ) := shortTieError d.D d.f.T 1 (d.y b z)
def high (b : Bool) (z : ShortOrderedZ) := d.R 6 b z + d.R 7 b z
def moving (z : ShortOrderedZ) := d.H * shortTieVariation d.D d.f.hc d.f.T ![z.2]
    (fun w => d.G z w / d.H) z.2 z.2 z.1
abbrev total := shortTieSignedRemainder d.D d.f.hc d.f.T d.H
abbrev goal := d.x.r^4*d.x.A^(-(3/100:ℝ))+d.x.b₀*d.H*integratedVariance d.D d.x.η+d.H/d.x.M
abbrev budget (k : ℕ) := (d.W k)^40*d.goal
def Cost (F : ShortOrderedZ → ℝ) (c : ℝ) : Prop := Integrable F d.χ ∧ listAbs d.χ F ≤ c
def Ends (F : Bool → ShortOrderedZ → ℝ) (k : ℕ) := ∀ b, d.Cost (F b) (d.budget k)
def Pay (F : ShortOrderedZ → ℝ) (k : ℕ) := d.Cost F (d.budget k)

def scope (s : ShortScope) : Twig.Fixed :=
  ⟨s.β,s.beta,s.K,s.B,s.top,s.C,s.Cw,s.Q,s.Cv,s.interior,s.c,s.cw,s.q,s.cv⟩
def band : Twig.Band (scope s) :=
  ⟨n,d.x.ρ,d.x.hρ,d.x.ht,d.x.O,d.x.time,d.x.ordinary,d.x.μ,d.x.penalty,d.x.controls,
    d.x.delta,(by simpa only [atProfile,d.x.time.1] using d.x.cap),d.x.poly,d.x.i,d.x.high,d.x.band,d.x.near,d.x.U,d.x.coarse,
    d.x.geometry,d.f.m,d.f.hm,d.f.size,d.f.ht,d.f.hc⟩

structure Geometry (k : ℕ) : Prop where
  large : 100000 ≤ k
  high : (k:ℝ) ≤ d.x.A
  constants : s.β ≤ k ∧ s.K.far ≤ k ∧ s.C ≤ k
  trial : MomentTrial d.D
  finite : IsFiniteMeasure d.χ
  νdom : d.x.η ≤ d.ν
  small : d.χ.real univ ≤ 2*d.x.v
  dom : ∀ b, d.χ.map (shortOrderedEnd b) ≤ d.x.η
  carrier : ∀ᵐ q ∂d.x.η,
    q ∈ Ioo (0:Level) 1 ∩ freeSupport d.D ∧ q ∈ pinCarrier d.D d.x.v ∧
    d.u k ≤ (q:ℝ) ∧ d.u k ≤ cdf d.D ((q:ℝ)/2) ∧
    cdf d.D q+(varianceMap d.D q:ℝ) ≤ k*d.x.v ∧
    |rightCurvature d.D (varianceMap d.D q)| ≤ 3*d.x.b₀ ∧
    |imageMultiplier d.D (varianceMap d.D q)| ≤ 2
  sweep : ∀ q : Level, d.χ.real {z | z.2 ≤ q ∧ q ≤ z.1} ≤ d.H

structure Tail (k : ℕ) : Prop where
  earlier : Integrable (fun z => Real.sqrt (earlierSquareEnvelope d.D (d.u k) z)) d.ν ∧
    (∫ z, Real.sqrt (earlierSquareEnvelope d.D (d.u k) z) ∂d.ν) ≤ d.J k
  later : Integrable (Moving.scoreRate d.D) d.ν ∧
    (∫ z in {z : Level | d.x.v ≤ cdf d.D z}, Moving.scoreRate d.D z ∂d.ν) ≤ d.P k
  upper : Integrable d.T d.ν ∧
    (∫ z in {z : Level | d.x.v ≤ cdf d.D z}, Real.sqrt (d.T z) ∂d.ν) ≤ d.J k
  global : (∫ z, d.T z ∂d.ν) ≤ (ell d.D.N)^100/(d.x.M*d.D.s)

structure Bounds (k : ℕ) : Prop where
  replica : Integrable (fun z => replicaMoment d.D z 1 2) d.ν ∧
    d.D₂ ≤ k*d.x.r^2*d.x.A^(-(2/3:ℝ))
  therm : ∀ b,
    d.Cost (d.T ∘ shortOrderedEnd b) (d.W k/(d.x.M*d.x.v)) ∧
    d.Cost (fun z => Real.sqrt (d.T (shortOrderedEnd b z))) (d.J k)
  cube : ∀ b, d.Cost (fun z => replicaMoment d.D (shortOrderedEnd b z) 1 3)
    (k*d.L^2/d.x.M)
  var : ∀ b, d.Cost (d.V ∘ shortOrderedEnd b) (integratedVariance d.D d.x.η)
  trim : Twig.Trim d.band

structure Good (k : ℕ) : Prop where
  geom : d.Geometry k
  tail : d.Tail k
  bounds : d.Bounds k

end ShortOrderedData

def ShortOrderedGeometryStatement : Prop := NormalizeStatement →
  ShortOrderedAlong (fun d k => d.Geometry k)

def ShortOrderedTailThermalStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Geometry k →
    Integrable d.T d.ν ∧ (∫ z, d.T z ∂d.ν) ≤ (ell d.D.N)^100/(d.x.M*d.D.s) ∧
    ∀ w ∈ Icc ((d.u k)^2) 1, (∫ z in {z : Level | w ≤ cdf d.D z}, d.T z ∂d.ν) ≤
      (d.W k)^2/(d.x.M*w))

def ShortOrderedTailScoreStatement : Prop :=
  ShortOrderedAlong (fun d k => d.Geometry k → Integrable (Moving.scoreRate d.D) d.ν ∧
    (∫ z in {z : Level | d.x.v ≤ cdf d.D z}, Moving.scoreRate d.D z ∂d.ν) ≤ d.P k)

def ShortOrderedTailBandsStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Geometry k →
  (Integrable d.T d.ν ∧ (∫ z, d.T z ∂d.ν) ≤ (ell d.D.N)^100/(d.x.M*d.D.s) ∧
    ∀ w ∈ Icc ((d.u k)^2) 1, (∫ z in {z : Level | w ≤ cdf d.D z}, d.T z ∂d.ν) ≤
      (d.W k)^2/(d.x.M*w)) →
  (Integrable (Moving.scoreRate d.D) d.ν ∧
    (∫ z in {z : Level | d.x.v ≤ cdf d.D z}, Moving.scoreRate d.D z ∂d.ν) ≤ d.P k) →
  d.Tail k

def ShortOrderedReplicaStatement : Prop :=
  ShortOrderedAlong (fun d k => Integrable (fun z => replicaMoment d.D z 1 2) d.ν ∧
    d.D₂ ≤ k*d.x.r^2*d.x.A^(-(2/3:ℝ)))

def ShortOrderedPullStatement : Prop :=
  ∀ {s n} (d : ShortOrderedData s n) k, d.Geometry k →
  (Integrable (fun z => replicaMoment d.D z 1 2) d.ν ∧
    d.D₂ ≤ k*d.x.r^2*d.x.A^(-(2/3:ℝ))) →
  Twig.Trim d.band → ∀ C G : ℝ, 1 ≤ C → 1 ≤ G → C ≤ k → G ≤ k →
    Twig.Therm d.band C → Twig.Cube d.band G → d.Bounds k

def ShortOrderedInputsStatement : Prop :=
  NormalizeStatement → ShortOrderedAlong (fun d k => d.Good k)

end
end SKSharp
