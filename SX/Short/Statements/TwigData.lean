module
public import SX.Short.Statements.TwigTargets
public import EnergyThermalUpperWeighted
public import EnergyPairProjection
public import UShortTrialMoments

@[expose] public section

open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup ProbabilityTheory
open scoped Classical InnerProductSpace

namespace SKSharp.Twig
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Scalar SKSharp.Path UpperFlank BudgetScale

structure Fixed where
  β : ℝ
  β₁ : 1 < β
  K : Constants β
  B : ℕ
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

structure Band (f : Fixed) where
  n : ℕ
  ρ : ℝ
  hρ : hardStart n ≤ ρ
  half : ρ ≤ 1/2
  O : Trial
  node : AtTimeSumNode n f.β ρ O
  ordinary : Ordinary O
  μ : Profile O.s
  pen : Penalized (atProfile O μ) (trialCenter O)
  cdfCtrl : CDFControls (atProfile O μ) f.top f.C (f.Cw*pressureWidth (atProfile O μ))
  widthCtrl : f.Cw*pressureWidth (atProfile O μ) ≤ f.Q*(root n)^40
  upper : (atProfile O μ).ρ/hardStart (atProfile O μ).N ≤ (radius (atProfile O μ).N)^(-(7/20:ℝ))
  poly : (atProfile O μ).ρ/hardStart (atProfile O μ).N ≤ (ell n)^f.B
  h : ℕ
  floor : ((atProfile O μ).ρ/hardStart (atProfile O μ).N)^(-(501/500:ℝ)) ≤
    bandValue (atProfile O μ).s h
  cap : bandValue (atProfile O μ).s h ≤ 1
  near : ScalarNearBandOn (atProfile O μ) h f.K.far f.Cv
  U : Finset (ℝ × ℝ)
  coarse :
    let D := atProfile O μ
    let A := D.ρ/hardStart D.N
    ∀ x ∉ coarseDiscard U, ∀ a b : ℝ, x ∈ Icc a b →
      (((freeMeasure D).restrict (cdfBand D h)).map (BandIntervalAxis.coordinate D .scalar)).real
        (Icc a b) ≤ upperSlope A (bandValue D.s h)*(b-a+rankWidth (radius D.N) A)
  geometry : ShortBandGeometry O (atProfile O μ) f.top h f.K.far f.Cv U
  row : ℕ
  hr : 0 < row
  hN : (atProfile O μ).N = row+1
  ht : (atProfile O μ).ρ ∈ Ioo (0:ℝ) 1
  hc : WeakClock (atProfile O μ)

variable {f : Fixed}

namespace Band
variable (b : Band f)

abbrev D := atProfile b.O b.μ
abbrev r := radius b.D.N
abbrev v := bandValue b.D.s b.h
abbrev A := b.D.ρ/hardStart b.D.N
abbrev H := rankWidth b.r b.A
abbrev W := UpperFlank.width b.r b.A
abbrev M := clockMass b.D.N b.D.β b.D.ρ
abbrev L := 1+Real.log b.A
abbrev d := shortResponseDepth b.D.N
abbrev η := earlyLongOriginal b.O b.D f.top b.h f.K.far b.U
abbrev Δ := f.Cw*pressureWidth b.D
abbrev F := fineDensity b.A b.v
abbrev u := b.r^(1/10:ℝ)
abbrev R := 4320*b.H/(b.M*b.v^2*b.u)
abbrev T (q : Level) := 8*physicalThermalSquare b.D q+2*b.R
abbrev slope (p p' : Level) := ((varianceMap b.D p':ℝ)-varianceMap b.D p)+
    (freeMeasure b.D).real (Ioc p p')
abbrev site := CompactRow.ofTrial b.D b.hr b.ht b.hc

end Band

def Often (f : Fixed) (P : Band f → Prop) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ b : Band f, b.n = n → P b

def rate (k m : ℕ) := (2:ℝ)^(k*(m+1)^2)

structure Arm (l : ℕ) where
  slot : Fin l
  i : ℕ
  j : ℕ
  distinct : i ≠ j
  side : Bool
  swap : Bool
  ex : Bool
  ey : Bool

abbrev Label (l : ℕ) := Name (JointName l)
abbrev Tree (l : ℕ) := CompactTree (Label l)
variable {l : ℕ} (b : Band f)

namespace Arm
variable (e : Arm l)

abbrev old : Label l := .inl (some e.slot,e.side)
abbrev x : Label l := mark e.i e.ex
abbrev y : Label l := mark e.j e.ey
abbrev left : Label l := if e.swap then mark e.j (!e.ey) else mark e.i (!e.ex)
abbrev right : Label l := if e.swap then mark e.i (!e.ex) else mark e.j (!e.ey)
def valid (q : Level) (U : Tree l) : Prop :=
  Sites.Before q U ∧ U.labels = e.old ::ₘ e.x ::ₘ e.y ::ₘ 0 ∧
  U.orderedForks ∧ U.occupied ∧ U.size ≤ 5

end Arm

abbrev group (e : Arm l) (τ : Fin l → Level) (G : JointTest l b.D.N) :=
  shortTwigGroup b.D b.ht.1 b.site τ G e.slot e.i e.j e.side e.swap e.ex e.ey

def raw (e : Arm l) (τ : Fin l → Level) (G : JointTest l b.D.N) (p : Level) (U : Tree l) : ℝ :=
  productMoment b.D b.ht.1 G {e.i,e.j} (shortTwigTree τ e.slot e.side U p
    (.leaf (e.left ::ₘ Sum.inl (none,false) ::ₘ 0)) (.leaf (e.right ::ₘ Sum.inl (none,true) ::ₘ 0)))

def coeff (e : Arm l) (τ : Fin l → Level) (s : Level) (U : Tree l) : ℝ :=
  let w := CompactWeights.ofFree b.D.s (freeMeasure b.D)
  let a : JointName l := (none,false)
  let c : JointName l := (none,true)
  (CompactTree.twig (.inl a)).choose w e.left s fun L =>
    (CompactTree.twig (.inl c)).choose w e.right s fun R =>
      scalarFactor b.site b.D.profile.val (pair a c) {e.i,e.j} (shortTwigTree τ e.slot e.side U s L R)

def exterior (D : Trial) (q : Level) (e : Arm l) (F : Tree l → ℝ) :=
  (CompactTree.twig e.old).run (.ofFree D.s (freeMeasure D)) q [e.x,e.y] F

abbrev PairZ := Level × Level
abbrev clipG (q : Level) : JointTest 1 b.D.N := fun y =>
  centeredPairClipAt b.D b.H q (y (some 0,false)) (y (some 0,true))
abbrev ordV (e : Arm 1) (q : Level) := group b e (fun _ => q) (clipG b q)
abbrev ordL (e : Arm 1) (z : PairZ) := ordV b e z.2 z.2 z.2 - ordV b e z.2 z.1 z.2
abbrev ordE (e : Arm 1) (z : PairZ) := ordV b e z.2 z.1 z.1 - ordV b e z.2 z.1 z.2
abbrev ordA (e : Arm 1) (z : PairZ) := ordV b e z.2 z.2 z.2 - ordV b e z.2 z.1 z.1

def Ord (π : Measure PairZ) : Prop :=
  ActualOrderedGeometry b.D (earlyLongBand b.O b.D f.top f.C b.h f.K.far b.U)
    (earlyLongKeep b.D b.h f.K.far f.C) b.H b.W (nativeNearHeight b.D) π

abbrev selected (π : Measure PairZ) :=
  let η := earlyLongBand b.O b.D f.top f.C b.h f.K.far b.U
  selectedPairList π (pairRank η) η b.r b.A b.d 0

structure Shift (Z : Type) [MeasurableSpace Z] (a : ℕ) where
  ζ : Measure Level
  finiteζ : IsFiniteMeasure ζ
  χ : Measure Z
  finiteχ : IsFiniteMeasure χ
  dom : ζ ≤ b.η
  x : Z → ℝ
  q : Z → Level
  j : ℕ
  m : ℕ
  l : ℕ
  mx : Measurable x
  mq : Measurable q
  xdom : χ.map x ≤ scheduledRankLaw ζ b.r b.A b.d j
  qdom : χ.map q ≤ ζ
  hj : (j:ℝ) ≤ (2*(f.Cv+1))*ell b.D.N
  hm : m ≤ b.d
  hl : l ≤ m+2
  link : ∀ᵐ z ∂χ, q z ≤ rankMark ζ 0 (x z) ∧ cellIndex b.W (q z) = cellIndex b.W (rankMark ζ 0 (x z))
  u : Fin l → Option ℝ
  hu : ∀ i s, u i = some s → s ∈ Icc 0 (upperRankShift b.r b.A m / 2)
  span :
    let τ := fun z i => rankHistoryMark ζ x q (u i) z
    let p := rankMark ζ (upperRankShift b.r b.A m) ∘ x
    let p' := rankMark ζ (2*upperRankShift b.r b.A m) ∘ x
    ∀ᵐ z ∂χ, Monotone (τ z) ∧ ∀ i,
      upperShift b.r b.A m ≤ b.F * ((p z:ℝ)-τ z i) ∧
      (p' z:ℝ)-τ z i ≤ upperTotalSpan b.r b.A j m
  S : ℝ
  Θ : ℝ
  posS : 0 < S
  posΘ : 0 < Θ
  G : Z → JointTest l b.D.N
  mG : ∀ y, Measurable fun z => G z y
  test : ∀ᵐ z ∂χ,
    shortTwigTest b.D (fun i => rankHistoryMark ζ x q (u i) z) (G z) m a b.W S Θ
  e : Arm l

namespace Shift
variable {b} {Z : Type} [MeasurableSpace Z] {a : ℕ} (s : Shift b Z a)
abbrev τ (z : Z) (i : Fin s.l) := rankHistoryMark s.ζ s.x s.q (s.u i) z
abbrev last : Fin s.l := ⟨s.l-1,by have := s.e.slot.isLt; omega⟩
abbrev t (z : Z) := s.τ z s.last
abbrev o (z : Z) := s.τ z s.e.slot
abbrev p := rankMark s.ζ (upperRankShift b.r b.A s.m) ∘ s.x
abbrev p' := rankMark s.ζ (2*upperRankShift b.r b.A s.m) ∘ s.x
abbrev δ := shortClockGap b.D s.ζ s.x b.r b.A s.m
abbrev h := upperShift b.r b.A s.m
abbrev spanMax := upperTotalSpan b.r b.A s.j s.m
abbrev V (z : Z) := group b s.e (s.τ z) (s.G z)
abbrev E (z : Z) := s.V z (s.p' z) (s.p' z) - s.V z (s.p' z) (s.p z)
abbrev L (z : Z) := (s.V z (s.p' z) (s.p z) - s.V z (s.p z) (s.p z))/s.δ z
abbrev K (k : ℕ) := rate k s.m * shortPolynomial s.j
end Shift

end
end SKSharp.Twig
