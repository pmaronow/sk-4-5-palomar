module
public import SX.Lower.Statements.Inputs
public import HeatTwoFullPrice
public import HeatFarMaskPay
public import UQMixedSlot
public import ShortMixedProjectedRun
public import EnergyThermalSignedWeighted
public import MovingList

@[expose] public section

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical ENNReal
namespace SKSharp.Low
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.CompactShape Heat.CompactTree Heat.Spine
open Heat.Placement Heat.Cubic LowerFork Thermal Cavity Scalar UpperFlank

variable {P : Parameters} {X : Sample P} {s : History.Word} {i j : ℕ}

abbrev OffIndex (s : History.Word) := Fin (row s).length
abbrev OffName (s : History.Word) := Name (JointName (row s).length)
abbrev OffTree (s : History.Word) := CompactTree (OffName s)
abbrev OffRoute (s : History.Word) := Route (OffName s)
def offL (s : History.Word) : JointName (row s).length := (none,false)
def offR (s : History.Word) : JointName (row s).length := (none,true)
def offSplit (U : OffTree s) (m : ℕ) := U.sharedLevel (markLeft m) (markRight m)

namespace Sample
variable (X : Sample P)

def offEnd (s : History.Word) (e : Bool) := X.mark (row s) e
def offOld (s : History.Word) := X.past (row s)

def offPoly : (t : History.Word) → ℝ → (Fin t.length → ℝ) → ℝ
  | [], _, _ => 1
  | e :: t, x, v =>
    offPoly t x (fun a => v a.castSucc) * v (Fin.last t.length) -
      X.average t e x (X.extend t e x (X.test t x))

def offCoeff (s : History.Word) (x : ℝ) (A : Finset (OffIndex s))
    (w : JointName (row s).length → Configuration X.D.N) : ℝ :=
  ∑ B ∈ A.powerset, (-1:ℝ)^(A.card-B.card) *
    X.offPoly (row s) x (fun a =>
      if a ∈ A then (if a ∈ B then 1 else 0) else X.charge (row s) a x w)

def offHits (s : History.Word) (x : ℝ) (i j : ℕ) (U : OffTree s) : Finset (OffIndex s) :=
  Finset.univ.filter fun a => X.offOld s x a ∈ ({offSplit U i, offSplit U j} : Finset Level)

def offMoment (s : History.Word) (x : ℝ) (i j : ℕ) (A : Finset (OffIndex s))
    (U : OffTree s) : ℝ :=
  ∑ B ∈ A.powerset, (-1:ℝ)^B.card *
    clippedAnchorNamed (trialCompleted X.D X.ht.1) X.D.profile.val X.D.s (.inl (offL s))
      U (active {i,j})
      (fun z =>
        let w := readAssignment z
        X.offCoeff s x A (old w) *
          (∏ a ∈ A \ B, X.charge (row s) a x (old w)) *
          ∏ m ∈ ({i,j} : Labels), markedFluctuation X.D m U w)
      (fun ω => ∏ a ∈ B, anchorPredictor X.D X.ht.1 (X.offOld s x a) ω / X.widths (row s) a)

def offRun (s : History.Word) (i j : ℕ) (e : Bool) (x : ℝ) :=
  let u := X.times (row s) e x
  (jointTree u).run (.ofFree X.D.s (freeMeasure X.D)) 0 (tags marks {i,j}) fun U =>
    clockGateProduct (hardClockGate u.2) (offGates _ i j) U *
      (scalarFactor X.Q X.D.profile.val (pair (offL s) (offR s)) {i,j} U *
        X.offMoment s x i j (X.offHits s x i j U) U)

def offRaw (s : History.Word) (i j : ℕ) (e : Bool) (x : ℝ) :=
  offResponse X.D X.ht.1 X.Q (offL s) (offR s) (X.test (row s) x) i j (X.offEnd s e x)
    (jointTree (X.times (row s) e x))

end Sample

structure OffPanel (X : Sample P) (s : History.Word) (i j : ℕ) where
  p : Level
  q : Level
  oldTime : OffIndex s → Level
  names : List (OffName s × ClockLevel)
  γ : ℝ → Times
  comb : CombPanel (offL s) (offR s) p q (jointPast oldTime) names {i,j}
  meas : Measurable γ
  root : ∀ x, γ x = rootPanelAt q (jointTree (oldTime,p)) (γ x) (fun _ => 0)
  past : ∀ x ∈ X.region, ∀ a, γ x (oldTime a) = X.offOld s x a
  now : ∀ x ∈ X.region, γ x p = X.offEnd s false x
  assigned : ∀ x ∈ X.region, ∀ e,
    Assigned (offL s) (offR s) p q (jointPast oldTime)
      (Function.update (γ x) p (X.offEnd s e x))

namespace OffPanel
variable (B : OffPanel X s i j)

def base : OffTree s := jointTree (B.oldTime,B.p)
def list := (routes B.q B.names B.base).filter (fun R => decide (OffPair R.tree B.p {i,j}))
def hits (R : OffRoute s) : Finset (OffIndex s) :=
  Finset.univ.filter fun a => B.oldTime a ∈ ({offSplit R.tree i, offSplit R.tree j} : Finset Level)

def atEnd (e : Bool) (x : ℝ) (σ : Times) := Function.update σ B.p (X.offEnd s e x)
def ordered (R : OffRoute s) (e : Bool) (x : ℝ) (σ : Times) :=
  StrictAt 0 (R.tree.retimeClocks (B.atEnd e x σ))
def value (R : OffRoute s) (e : Bool) (x : ℝ) (σ : Times) :=
  X.offMoment s x i j (B.hits R) (R.tree.retimeClocks (B.atEnd e x σ))
def factor (R : OffRoute s) (e : Bool) (x : ℝ) (σ : Times) :=
  panelCoefficient X.D X.Q (offL s) (offR s) {i,j} R (B.atEnd e x σ)

def term (R : OffRoute s) (e : Bool) (x : ℝ) (σ : Times) :=
  if B.ordered R e x σ then B.factor R e x σ * B.value R e x σ else 0

def move (R : OffRoute s) (x : ℝ) (σ : Times) :=
  if B.ordered R false x σ ∧ B.ordered R true x σ then
    B.factor R true x σ * (B.value R true x σ - B.value R false x σ) else 0

def read (R : OffRoute s) (f : ℝ → Times → ℝ) (x : ℝ) :=
  integrateSlots (freeMeasure X.D) (f x) R.freeSlots (B.γ x)

def moving (R : OffRoute s) := B.read R (B.move R)
def error (R : OffRoute s) (x : ℝ) :=
  B.read R (B.term R true) x - B.read R (B.term R false) x - B.moving R x

def aligned (x : ℝ) (σ : Times) :=
  ∀ u ∈ insert B.q B.base.forkNodes, σ u = B.γ x u

end OffPanel

def OffPanelStatement : Prop :=
  ∀ (P : Parameters) (g : ℕ), ∃ C : ℕ, ∀ X : Sample P, X.Geo g → X.Charts →
    ∀ s : History.Word, s.length < X.d → ∀ i j, i ≠ j →
    ∃ B : OffPanel X s i j, (B.list.length : ℝ) ≤ Sides.price s.length C

def OffDeletionStatement : Prop :=
  Shared → ∀ (P : Parameters) (X : Sample P), X.Charts →
    ∀ s : History.Word, s.length < X.d → ∀ i j, i ≠ j →
    ∀ e x, x ∈ X.region → X.offRaw s i j e x = X.offRun s i j e x

def OffRegular (X : Sample P) :=
  ∀ s : History.Word, s.length < X.d → ∀ i j, i ≠ j →
    ∀ B : OffPanel X s i j,
    (∀ e x, x ∈ X.region → X.offRun s i j e x =
      (B.list.map fun R => B.read R (B.term R e) x).sum) ∧
    ∀ R ∈ B.list, Integrable (B.error R) X.χ ∧ Integrable (B.moving R) X.χ ∧
      ∀ f ∈ insert (B.move R) (Set.range (B.term R)),
        Measurable (Function.uncurry (fun x => X.region.indicator f x)) ∧
        ∃ L : ℝ, ∀ x ∈ X.region, ∀ σ, |f x σ| ≤ L

def OffStampStatement : Prop :=
  Shared → ∀ (P : Parameters) g (X : Sample P), X.Geo g → X.Charts → OffRegular X

def offOrder (s : History.Word) : ℕ := 4 * (s.length + 1)

def OffCeiling (X : Sample P) (s : History.Word) (x : ℝ) (z : Level)
    (V : Finset Level) (g : ℝ) :=
  X.r^2 ≤ g ∧
  (z ∉ Icc (translatedMark 0 x) (X.offEnd s true x) →
    Path.replicaMoment X.D z 1 2 ≤ g ∧
    ∀ a : OffIndex s, ∀ u : Option Level, (∀ t ∈ u, t ∈ V) →
      optionalMoment X.D X.ht.1 (X.widths (row s) a) (offOrder s) 2
        (X.offOld s x a) z u ≤ g)

def OffEnvelopes (X : Sample P) (C : ℕ) :=
  ∀ s : History.Word, s.length < X.d → ∀ i j, i ≠ j →
    ∀ B : OffPanel X s i j, ∀ R ∈ B.list, ∀ e x, x ∈ X.region →
    ∀ σ, B.aligned x σ → B.ordered R e x σ →
    let U := R.tree.retimeClocks (B.atEnd e x σ)
    ∀ g h, OffCeiling X s x (offSplit U i) U.forkNodes g →
      OffCeiling X s x (offSplit U j) U.forkNodes h →
      |B.value R e x σ| ≤ Sides.price s.length C * (g+h)

def OffEnvelopeStatement : Prop :=
  Shared → ∀ (P : Parameters) (g m : ℕ), ∃ C, Along P fun X =>
    X.Geo g → X.Charts → X.Moments m → OffEnvelopes X C

def OffCuts (X : Sample P) (C : ℕ) :=
  ∀ s : History.Word, s.length < X.d → ∀ i j, i ≠ j →
    ∀ B : OffPanel X s i j, ∀ R ∈ B.list, ∀ e (m : ℕ), m ∈ ({i,j} : Labels) →
    ∀ o : Option Level, (∀ v ∈ o, v ∈ R.freeSlots) →
    ∃ J : Level → ℝ, Integrable J (freeMeasure X.D) ∧ (∀ z, 0 ≤ J z) ∧
      (∫ z, J z ∂freeMeasure X.D) ≤ Sides.price s.length C * X.r^2 ∧
      ∀ τ : Times, ∃ g : ℝ → ℝ, Integrable g X.χ ∧
        (∫ x, g x ∂X.χ) ≤ Sides.price s.length C * X.r^2 +
          (if offSplit R.tree m ∈ R.freeSlots ∧ offSplit R.tree m ∉ o then
            J (τ (offSplit R.tree m)) else 0) ∧
        ∀ᵐ x ∂X.χ, 0 ≤ g x ∧ ∀ z,
          let σ := rootPanelAt B.q B.base (B.γ x) (maskTimes o τ z)
          maskHit o (X.offEnd s false x) (X.offEnd s true x) σ →
          B.ordered R e x σ →
          let U := R.tree.retimeClocks (B.atEnd e x σ)
          OffCeiling X s x (offSplit U m) U.forkNodes (g x)

def OffCutsStatement : Prop :=
  ∀ (P : Parameters) (g : ℕ), ∃ C, Along P fun X =>
    X.Geo g → X.Charts → OffCuts X C

def OffErrors (X : Sample P) (C : ℕ) :=
  ∀ s : History.Word, s.length < X.d → ∀ i j, i ≠ j →
    ∀ B : OffPanel X s i j, ∀ R ∈ B.list,
      Bill X.χ (B.error R) (Sides.price s.length C * X.r^3)

def OffFreezeStatement : Prop :=
  Shared → ∀ (P : Parameters) (g a b : ℕ), ∃ C, Along P fun X =>
    X.Geo g → X.Charts → OffRegular X → OffEnvelopes X a → OffCuts X b → OffErrors X C

namespace Sample
variable (X : Sample P)

def offWeight (s : History.Word) (x : ℝ) :=
  jointSideAverage X.D (X.times (row s) false x)
    (fun w => 1 + ∑ a, |X.charge (row s) a x w|^(offOrder s))

def offFresh (s : History.Word) (z : Level) (x : ℝ) :=
  if z ≤ X.offEnd s false x then
    ∫ ω, X.offWeight s x ω * Path.read X.D z
      (fun u => (terminalIncrement X.D (X.offEnd s false x) (X.offEnd s true x) u)^2) ω
      ∂Path.law X.D
  else 0

def offSpread (s : History.Word) (a : OffIndex s) (x : ℝ) :=
  let q := X.offOld s x a
  let f := terminalIncrement X.D (X.offEnd s false x) (X.offEnd s true x)
  ∫ ω, X.offWeight s x ω *
    Path.read X.D q (fun u => (f u - Path.read X.D q f u.1)^2) ω ∂Path.law X.D

def offTrace (s : History.Word) (a : OffIndex s) (x : ℝ) :=
  ∫ ω, X.offWeight s x ω * (Energy.V X.D (X.offOld s x a) ω +
    Energy.V X.D (X.offEnd s false x) ω) ∂Path.law X.D

def offPrescribed (s : History.Word) (x : ℝ) :=
  ∑ a : OffIndex s, (X.offSpread s a x + physicalThermalSquare X.D (X.offOld s x a))

def offNoise (s : History.Word) (x : ℝ) (a : OffIndex s)
    (w : JointName (row s).length → Configuration X.D.N) (ω : Path.Point X.D) :=
  X.charge (row s) a x w - centeredSelf X.D (X.offOld s x a) ω / X.widths (row s) a

def offSide (s : History.Word) (x : ℝ) (A : Finset (OffIndex s))
    (S : Spine (OffName s)) (ω : Path.Point X.D) (ζ : SideOutcome X.D.N S) :=
  let w := old (sideSpin X.D S ζ)
  X.offCoeff s x A w * ∏ a ∈ A, X.offNoise s x a w ω

def offInc (s : History.Word) (x : ℝ) (S : Spine (OffName s)) (u : OffName s)
    (ω : Path.Point X.D) (ζ : SideOutcome X.D.N S) :=
  terminalIncrement X.D (X.offEnd s false x) (X.offEnd s true x) (ω,sideSpin X.D S ζ u)

def offOne (s : History.Word) (x : ℝ) (A : Finset (OffIndex s))
    (S : Spine (OffName s)) (u : OffName s) (ω : Path.Point X.D) :=
  ∫ ζ, X.offSide s x A S ω ζ * X.offInc s x S u ω ζ ∂exteriorSideKernel X.D S ω

def offTwo (s : History.Word) (x : ℝ) (A : Finset (OffIndex s))
    (S : Spine (OffName s)) (u v : OffName s) :=
  ∫ ω, ∫ ζ, X.offSide s x A S ω ζ * (X.offInc s x S u ω ζ * X.offInc s x S v ω ζ)
    ∂exteriorSideKernel X.D S ω ∂Path.law X.D

end Sample

structure OffWeights (X : Sample P) (C : ℕ) : Prop where
  later : (∫ z in cutoffBand (P.J.a/2), Moving.scoreRate X.D z ∂freeMeasure X.D) ≤
    2^C * X.r^3
  mixed : bandScoreEnergy X.D (P.J.a/2) ≤ 2^C * X.r^3
  tail : (∫ z in cutoffBand (P.J.a/2), physicalThermalSquare X.D z ∂freeMeasure X.D) ≤
    2^C * X.r^3
  list : ∀ s : History.Word, s.length < X.d →
    let c := Sides.price s.length C
    let H := fun x ω => Real.sqrt (X.offWeight s x ω)
    Moving.Weight (Path.law X.D) X.χ H c (c*X.r^3) ∧
    ∀ x ∈ X.region, MemLp (X.offWeight s x) ⊤ (Path.law X.D) ∧
      (∫ ω, (X.offWeight s x ω)^2 ∂Path.law X.D) ≤ c ∧
      StronglyMeasurable[Path.past X.D (X.offEnd s false x)] (H x) ∧
      ∀ᵐ ω ∂Path.law X.D,
        |jointSideAverage X.D (X.times (row s) false x) (X.test (row s) x) ω| ≤ c * H x ω

def OffWeightsStatement : Prop :=
  Shared → ∀ (P : Parameters) (g m : ℕ), ∃ C, Along P fun X =>
    X.Geo g → X.Charts → X.Moments m → OffWeights X C

def OffPrices (X : Sample P) (C : ℕ) :=
  ∀ s : History.Word, s.length < X.d →
    Moving.Majorant X.χ (X.offPrescribed s) (Sides.price s.length C * X.r^3) ∧
    ∀ x ∈ X.region, 0 ≤ X.offPrescribed s x ∧
      ∀ a : OffIndex s, 0 ≤ X.offSpread s a x ∧ X.offSpread s a x ≤ X.offTrace s a x ∧
        4320 ≤ 2^C * (X.widths (row s) a)^2 *
          elapsedClock X.D (X.offOld s x a) (X.offEnd s false x)

def OffTraceStatement : Prop :=
  ∀ (P : Parameters) (g t : ℕ), ∃ C, Along P fun X =>
    X.Geo g → X.Charts → X.Thermal t → OffPrices X C

def OffFreshPrices (X : Sample P) (C : ℕ) :=
  ∀ s : History.Word, s.length < X.d →
    ∃ J : Level → ℝ, Integrable J (freeMeasure X.D) ∧ (∀ z, 0 ≤ J z) ∧
      (∫ z, J z ∂freeMeasure X.D) ≤ Sides.price s.length C * X.r^3 ∧
      ∀ z, Moving.Majorant X.χ (X.offFresh s z) (J z)

def OffFreshStatement : Prop :=
  ∀ (P : Parameters) (g w : ℕ), ∃ C, Along P fun X =>
    X.Geo g → X.Charts → OffWeights X w → OffFreshPrices X C

namespace OffPanel
variable (B : OffPanel X s i j)

def available (R : OffRoute s) (u : Level) :=
  u ∈ Set.range B.oldTime ∨ u ∈ R.freeSlots

def fee (x : ℝ) (σ : Times) (u : Level) :=
  if u ∈ Set.range B.oldTime then X.offPrescribed s x else X.offFresh s (σ u) x

def common (R : OffRoute s) (x : ℝ) (σ : Times) :=
  B.aligned x σ ∧ B.ordered R false x σ ∧ B.ordered R true x σ

def frame (R : OffRoute s) {k : ℕ} (S : Spine (OffName s)) (T : Fin k → OffTree s) :=
  Placement.Frame R.tree B.p B.base (.inl (offL s)) (.inl (offR s)) S T

def inner (R : OffRoute s) :=
  ∃ (k : ℕ) (S : Spine (OffName s)) (T : Fin k → OffTree s) (r t : Fin k),
    B.frame R S T ∧ BothInside T i j r t

def single (R : OffRoute s) (S : Spine (OffName s)) (u : OffName s) (v : Level) :=
  ∃ (k : ℕ) (T : Fin k → OffTree s) (r t : Fin k), B.frame R S T ∧ r ≠ t ∧
    ((OutsideOne S T i r u ∧ Inside T j t ∧ internalTime (T t) j = v) ∨
      (OutsideOne S T j r u ∧ Inside T i t ∧ internalTime (T t) i = v))

def double (R : OffRoute s) (S : Spine (OffName s)) (u v : OffName s) :=
  ∃ (k : ℕ) (T : Fin k → OffTree s) (r t : Fin k), B.frame R S T ∧ r ≠ t ∧
    OutsideOne S T i r u ∧ OutsideOne S T j t v

def vanish (R : OffRoute s) := ∀ᵐ x ∂X.χ, B.moving R x = 0

def paid (R : OffRoute s) (C : ℕ) := Bill X.χ (B.moving R) (Sides.price s.length C * X.r^3)

end OffPanel

def OffReadings (X : Sample P) :=
  ∀ s : History.Word, s.length < X.d → ∀ i j, i ≠ j →
    ∀ B : OffPanel X s i j, ∀ R ∈ B.list,
      (B.vanish R ∨ B.inner R ∨ (∃ S u v, B.single R S u v) ∨ (∃ S u v, B.double R S u v)) ∧
      (B.inner R → ∀ x ∈ X.region, ∀ σ, B.aligned x σ →
        B.move R x σ = pairMovement X.D X.ht.1 X.Q (offL s) (offR s) (X.test (row s) x)
          R i j B.p (X.offEnd s true x) σ) ∧
      (∀ S u v, B.single R S u v →
        B.available R (exteriorDeparture 0 S u) ∧ v ∈ R.freeSlots ∧
        exteriorDeparture 0 S u ≠ v ∧ S.avoidsWindow {v} ∧
        ∀ x ∈ X.region, ∀ σ, B.common R x σ →
          let F := X.offOne s x (B.hits R) (S.retimeClocks σ) u
          X.offEnd s true x < σ v ∧ MemLp F ⊤ (Path.law X.D) ∧
          (∫ ω, F ω ∂Path.law X.D) = 0 ∧
          B.value R true x σ - B.value R false x σ =
            ∫ ω, F ω * planted X.D (σ v) ω ∂Path.law X.D) ∧
      (∀ S u v, B.double R S u v →
        B.available R (exteriorDeparture 0 S u) ∧ B.available R (exteriorDeparture 0 S v) ∧
        ∀ x ∈ X.region, ∀ σ, B.common R x σ →
          B.value R true x σ - B.value R false x σ =
            X.offTwo s x (B.hits R) (S.retimeClocks σ) u v)

def OffReadingsStatement : Prop :=
  Shared → ∀ (P : Parameters) g (X : Sample P), X.Geo g → X.Charts → OffReadings X

def OffSingles (X : Sample P) (C : ℕ) :=
  ∀ s : History.Word, s.length < X.d → ∀ i j, i ≠ j →
    ∀ B : OffPanel X s i j, ∀ R ∈ B.list, ∀ S u v, B.single R S u v →
    ∀ x ∈ X.region, ∀ σ, B.common R x σ →
      (∫ ω, (X.offOne s x (B.hits R) (S.retimeClocks σ) u ω)^2 ∂Path.law X.D) ≤
        Sides.price s.length C * B.fee x σ (exteriorDeparture 0 S u)

def OffDistinct (X : Sample P) (C : ℕ) :=
  ∀ s : History.Word, s.length < X.d → ∀ i j, i ≠ j →
    ∀ B : OffPanel X s i j, ∀ R ∈ B.list, ∀ S u v, B.double R S u v →
    (exteriorDeparture 0 S u = exteriorDeparture 0 S v →
      exteriorDeparture 0 S u ∉ Set.range B.oldTime) →
    ∀ x ∈ X.region, ∀ σ, B.common R x σ →
      |X.offTwo s x (B.hits R) (S.retimeClocks σ) u v| ≤ Sides.price s.length C *
        (B.fee x σ (exteriorDeparture 0 S u) + B.fee x σ (exteriorDeparture 0 S v))

def OffSideStatement : Prop :=
  Shared → ∀ (P : Parameters) (g m t : ℕ), ∃ C, Along P fun X =>
    X.Geo g → X.Charts → X.Moments m → OffPrices X t → OffReadings X →
    OffSingles X C ∧ OffDistinct X C

def OffRepeated (X : Sample P) (C : ℕ) :=
  ∀ s : History.Word, s.length < X.d → ∀ i j, i ≠ j →
    ∀ B : OffPanel X s i j, ∀ R ∈ B.list, ∀ S u v, B.double R S u v →
    exteriorDeparture 0 S u = exteriorDeparture 0 S v →
    exteriorDeparture 0 S u ∈ Set.range B.oldTime →
    ∀ x ∈ X.region, ∀ σ, B.common R x σ →
      |X.offTwo s x (B.hits R) (S.retimeClocks σ) u v| ≤
        Sides.price s.length C * X.offPrescribed s x

def OffRepeatStatement : Prop :=
  Shared → ∀ (P : Parameters) (g m t : ℕ), ∃ C, Along P fun X =>
    X.Geo g → X.Charts → X.Moments m → OffPrices X t → OffReadings X → OffRepeated X C

def OffLaterStatement : Prop :=
  Shared → ∀ (P : Parameters) (g w : ℕ), ∃ C, Along P fun X =>
    X.Geo g → X.Charts → OffRegular X → OffReadings X → OffWeights X w →
    ∀ s : History.Word, s.length < X.d → ∀ i j, i ≠ j →
    ∀ B : OffPanel X s i j, ∀ R ∈ B.list, B.inner R → B.paid R C

def OffMixedStatement : Prop :=
  Shared → ∀ (P : Parameters) (g w t f a : ℕ), ∃ C, Along P fun X =>
    X.Geo g → X.Charts → OffRegular X → OffReadings X → OffWeights X w →
    OffPrices X t → OffFreshPrices X f → OffSingles X a →
    ∀ s : History.Word, s.length < X.d → ∀ i j, i ≠ j →
    ∀ B : OffPanel X s i j, ∀ R ∈ B.list, ∀ S u v, B.single R S u v → B.paid R C

def OffOuterStatement : Prop :=
  Shared → ∀ (P : Parameters) (g t f a b : ℕ), ∃ C, Along P fun X =>
    X.Geo g → X.Charts → OffRegular X → OffReadings X →
    OffPrices X t → OffFreshPrices X f → OffDistinct X a → OffRepeated X b →
    ∀ s : History.Word, s.length < X.d → ∀ i j, i ≠ j →
    ∀ B : OffPanel X s i j, ∀ R ∈ B.list, ∀ S u v, B.double R S u v → B.paid R C

def OffSumStatement : Prop :=
  Shared → ∀ (P : Parameters) (g k a b : ℕ), ∃ C : ℕ, ∀ X : Sample P,
    X.Geo g → X.Charts → ∀ s : History.Word, s.length < X.d →
    (∀ i j : ℕ, i ≠ j →
      ∃ B : OffPanel X s i j, (B.list.length : ℝ) ≤ Sides.price s.length k ∧
        (∀ e x, x ∈ X.region → X.offRaw s i j e x =
          (B.list.map fun R => B.read R (B.term R e) x).sum) ∧
        (∀ R ∈ B.list, Bill X.χ (B.error R) (Sides.price s.length a * X.r^3) ∧ B.paid R b)) →
      Bill X.χ (History.increment (X.slot (row s) 3)) (Sides.price s.length C * X.r^3)

end
end SKSharp.Low
