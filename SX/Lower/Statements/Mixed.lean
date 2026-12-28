module
public import SX.Lower.Statements.Start
public import ShortMixedEarlierDirect
public import ShortMixedLaterAverage
public import ShortMixedAnchorForkRead
public import ShortMixedAnchorPriceRead
public import ShortMixedForkThermal
public import ShortMixedJointFork
public import EnergyThermalLowerApply
public import MovingTrace

@[expose] public section

open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology ENNReal

namespace SKSharp.Low
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.CompactShape Heat.Placement LowerFork Cavity

variable {P : Parameters} {X : Sample P} {s : History.Word}

abbrev MixOld (s : History.Word) := JointName s.length ⊕ Bool
abbrev MixName (s : History.Word) := Name (MixOld s)
abbrev MixTree (s : History.Word) := CompactTree (MixName s)
def mixMoving (s : History.Word) (b : Bool) : MixOld s := .inl (none,b)
def mixSide (s : History.Word) : Finset (JointName s.length) :=
  Finset.univ.filter fun a => a.1.isSome
def mixNames (s : History.Word) (i : ℕ) :=
  projectedNames (jointInclusion (JointName s.length)) (mixSide s) i

namespace Sample
variable (X : Sample P)

def mixG (s : History.Word) (x : ℝ) (w : MixOld s → Configuration X.D.N) :=
  X.test s x (w ∘ jointInclusion (JointName s.length))

def mixJ (s : History.Word) (e : Bool) (x : ℝ) :=
  augmentedMixedTest X.D (X.mixG s x) (X.mark s e x) (.inr false) (.inr true)

def mixRoot (s : History.Word) (e : Bool) (x : ℝ) (aug : Bool) (q : Level) : MixTree s :=
  let past := jointPast (X.past s x)
  combTree (.inl (mixMoving s false)) (.inl (mixMoving s true)) q
    (if aug then jointAugment past (X.mark s e x)
     else renameObservations (renameObserved (jointInclusion (JointName s.length))) past)

def mixCharge (s : History.Word) (e : Bool) (x : ℝ) (i j : ℕ) (aug : Bool) (U : MixTree s) :=
  (if aug then clippedProductMoment X.D X.ht.1 X.D.profile.val (X.mixJ s e x) {i} U
   else clippedProductMoment X.D X.ht.1 X.D.profile.val (X.mixG s x) {i,j} U) -
    mixedProjectedMoment X.D X.ht.1 (X.mixG s x) (X.mark s e x)
      (mixMoving s false) i (mixNames s i) U

def mixFactor (s : History.Word) (i j : ℕ) (q : Level) (U : MixTree s) :=
  clockGateProduct (hardClockGate q) (mixedSplitGates i j) U *
    projectedScalarFactor X.D (mixMoving s false) (mixMoving s true) i j U

def mixRun (s : History.Word) (e : Bool) (x : ℝ) (i j : ℕ) (aug : Bool) (q : Level) :=
  (X.mixRoot s e x aug q).run (.ofFree X.D.s (freeMeasure X.D)) 0 (marks i ++ marks j)
    fun U => X.mixFactor s i j q U * X.mixCharge s e x i j aug U

def mixOrder (s : History.Word) (e : Bool) (x : ℝ) (i j : ℕ) :=
  let p := X.mark s e x
  X.mixRun s e x i j false p - limUnder (𝓝[>] p) (X.mixRun s e x i j true)

def MixSlope : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ e,
    AEStronglyMeasurable (X.slope s e) X.χ ∧ ∀ x ∈ X.region,
      jointSlope X.D X.ht.1 X.Q (X.mixJ s e x) (mixMoving s false) (mixMoving s true)
        (jointAugment (jointPast (X.past s x)) (X.mark s e x)) (X.mark s e x) =
        X.width s * X.slope s e x

def MixRight : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region → ∀ i j, i ≠ j →
    let p := X.mark s e x
    let f := X.mixRun s e x i j true
    p < 1 ∧ Tendsto f (𝓝[>] p) (𝓝 (limUnder (𝓝[>] p) f)) ∧
      ∀ K : RightFrame (MixName s) (marks i ++ marks j),
        (∀ q, K.treeAt q = X.mixRoot s e x true q) →
        jointMixedError X.D X.ht.1 (X.test s x) (none,false) (none,true)
          (jointPast (X.past s x)) p (mixSide s) i j K = X.mixOrder s e x i j

def MixIdentity : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
    X.mixed s e x = X.Q.alpha^2/8 * poolAverage (Finset.range 4) 2 (fun A =>
      let i := combMark A
      let j := combMark (A.erase i)
      X.mixOrder s e x i j + X.mixOrder s e x j i)

def mixVariance (s : History.Word) (e : Bool) (x : ℝ) :=
  ∫ ω, X.sidePower s e 2 x ω * Energy.drawThermal X.D (X.mark s e x) ω ∂Path.law X.D

def mixLocal (s : History.Word) (e : Bool) (x : ℝ) :=
  X.mixVariance s e x + physicalThermalSquare X.D (X.mark s e x) +
    ∑ i, physicalThermalSquare X.D (X.past s x i)

def mixTail := (freeMeasure X.D).restrict (Thermal.cutoffBand (P.J.a / 2))

def mixReserve (g : ℕ) := (2:ℝ)^g * X.r^3

def mixAllowance (g : ℕ) (s : History.Word) (e : Bool) (x : ℝ) :=
  X.mixLocal s e x + X.mixReserve g

def MixLocal (c : ℕ) : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ e,
    Moving.Majorant X.χ (X.mixLocal s e) (Sides.price (depth s) c * X.r^3)

structure MixBudget (g : ℕ) : Prop where
  marks : ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
    P.J.a ≤ (X.mark s e x : ℝ) ∧ ∀ i, P.J.a ≤ (X.past s x i : ℝ)
  earlier : ∀ z p : Level, (z:ℝ) < P.J.a/2 → P.J.a ≤ (p:ℝ) →
    (∫ y, (Path.partner X.D p y)^2 ∂Path.branchLaw X.D z) ≤ X.mixReserve g
  tail : (∫ z, physicalThermalSquare X.D z ∂X.mixTail) ≤ X.mixReserve g
  score : 16 * (∫ z, Moving.meanEnergy X.D z ∂X.mixTail) +
    8 * (∫ z, longitudinal X.D z ∂X.mixTail) ≤ X.mixReserve g

end Sample

structure MixRow (X : Sample P) (s : History.Word) where
  hs : s.length ≤ X.d
  e : Bool
  x : ℝ
  hx : x ∈ X.region
  i : ℕ
  j : ℕ
  ne : i ≠ j
  aug : Bool
  q : Level
  time : if aug then q ∈ Ioo (X.mark s e x) 1 else q = X.mark s e x

namespace MixRow
variable (B : MixRow X s)

def p := X.mark s B.e B.x
def root := X.mixRoot s B.e B.x B.aug B.q
def current (b : Bool) : MixName s := if B.aug then .inl (.inr b) else mark B.j b
def keep (a : MixName s) (z : MixName s) : Prop :=
  z = a ∨ (∃ b, z = B.current b) ∨ ∃ o ∈ mixSide s, z = .inl (.inl o)
def run := X.mixRun s B.e B.x B.i B.j B.aug B.q
def charge := X.mixCharge s B.e B.x B.i B.j B.aug
def A := X.mixVariance s B.e B.x
def cost (g : ℕ) := X.mixAllowance g s B.e B.x
def z (U : MixTree s) := U.sharedLevel (mark B.i false) (mark B.i true)

end MixRow

variable {B : MixRow X s}

structure MixPanel (B : MixRow X s) where
  slots : List (MixName s × ClockLevel)
  fresh : slots.map Prod.fst = marks B.i ++ marks B.j
  unused : Unused 0 B.root slots
  top : (1:ClockLevel) ∉ slots.map Prod.snd
  R : Route (MixName s)
  mem : R ∈ routes 0 slots B.root

namespace MixPanel
variable (C : MixPanel B)

def tree (σ : Times) := C.R.tree.retimeClocks σ
def pivot := B.z C.R.tree
def coeff (σ : Times) :=
  C.R.factor (.ofFree X.D.s (freeMeasure X.D)) σ * X.mixFactor s B.i B.j B.q (C.tree σ)
def term (σ : Times) := C.coeff σ * B.charge (C.tree σ)
def price := integrateSlots (freeMeasure X.D) C.term C.R.freeSlots id
def fixed (_ : MixPanel B) := insert 0 (insert 1 B.root.forkNodes)
def clean (σ : Times) : Prop :=
  (∀ u ∈ C.fixed, σ u = u) ∧ (∀ u ∈ C.R.freeSlots, σ u ∉ C.fixed) ∧
    InjOn σ {u | u ∈ C.R.freeSlots}
def live (σ : Times) := C.clean σ ∧ C.term σ ≠ 0

def through (σ : Times) (a : MixName s) :=
  B.p ≤ (C.tree σ).sharedLevel a (.inl (mixMoving s false))

structure Valid (σ : Times) : Prop where
  strict : StrictAt 0 (C.tree σ)
  unique : (C.tree σ).labels.Nodup
  off : ¬ (C.tree σ).shareLeaf (mark B.i false) (mark B.i true)
  split : B.z (C.tree σ) = σ C.pivot
  stamp : (C.tree σ).sharedLevel (mark B.j false) (mark B.j true) = B.q
  origin : C.pivot ∈ C.R.freeSlots ∨ C.pivot = B.p ∨ ∃ i, C.pivot = X.past s B.x i

end MixPanel

variable {C : MixPanel B} {σ : Times}

structure MixFocus (C : MixPanel B) (σ : Times) where
  live : C.live σ
  label : MixName s
  stem : Spine (MixName s)
  last : Multiset (MixName s)
  focus : (C.tree σ).focus label = some ⟨stem,last⟩
  through : C.through σ label

namespace MixFocus
variable (F : MixFocus C σ)
abbrev Ω := AnchoredOutcome X.D F.stem
def μ := anchoredLaw X.D X.ht.1 F.stem
def spins := anchoredSpins X.D F.stem F.last
def H (w : F.Ω) :=
  X.mixG s B.x (old (F.spins w)) *
    ((overlap X.D.N (F.spins w (B.current false)) (F.spins w (B.current true)) -
      expectedSelfOverlap X.D B.p) - anchorPredictor X.D X.ht.1 B.p w.1.1)
def W (w : F.Ω) := markedFluctuation X.D B.i (C.tree σ) (F.spins w)
def bridge (z : Level) := ∫ w, F.H w * centeredSelf X.D z (standardSKMarkedCompression w.1) ∂F.μ
def Late : Prop := B.p < B.z (C.tree σ) ∧
  B.z (C.tree σ) ≤ (C.tree σ).sharedLevel F.label (mark B.i false)
def Predict (K : ℝ) : Prop :=
  ∃ Y : F.Ω → ℝ, MemLp Y 2 F.μ ∧ (∫ w, F.H w * Y w ∂F.μ) = 0 ∧
    (∫ w, (F.W w - Y w)^2 ∂F.μ) ≤ K

end MixFocus

namespace Sample
variable (X : Sample P)
def MixPanelData (c : ℕ) : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (C : MixPanel B),
    Regular C.term ∧ Regular C.coeff ∧ (∀ σ, |C.coeff σ| ≤ Sides.price (depth s) c) ∧
      ∀ σ, C.live σ → C.Valid σ

def MixCount (c : ℕ) : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (K : ℝ), 0 ≤ K →
    (∀ C : MixPanel B, |C.price| ≤ K) → |B.run| ≤ Sides.price (depth s) c * K

def MixFork : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (C : MixPanel B) (σ : Times), C.live σ →
    ∃ (S : Spine (MixName s)) (D : CompactForest (MixName s)),
      C.tree σ = S.plug (.fork B.p D) ∧
      (∀ o ∈ mixSide s, Sum.inl (.inl o) ∈ S.labels) ∧
      (∀ a ∈ (C.tree σ).labels, C.through σ a ↔ a ∈ CompactTree.forestLabels D) ∧
      (∀ b, B.current b ∈ CompactTree.forestLabels D) ∧
      Scalar.separatedAtFork (B.current false) (B.current true) D

def MixRead : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (C : MixPanel B) (σ : Times),
    (C.live σ → Nonempty (MixFocus C σ)) ∧
    ∀ F : MixFocus C σ, MemLp F.H 2 F.μ ∧ MemLp F.W 2 F.μ ∧
      B.charge (C.tree σ) = ∫ w, F.H w * F.W w ∂F.μ

def MixSquare : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (C : MixPanel B) (σ : Times)
    (F : MixFocus C σ), (∫ w, (F.H w)^2 ∂F.μ) = B.A

def MixReach : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (C : MixPanel B) (σ : Times), C.live σ →
    ∃ b, C.through σ (MarkedNames.mark B.i b)

def MixEarlier : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (C : MixPanel B) (σ : Times)
    (F : MixFocus C σ), B.z (C.tree σ) < B.p →
    F.Predict (∫ y, (Path.partner X.D B.p y)^2 ∂Path.branchLaw X.D (B.z (C.tree σ)))

def MixEqual : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (C : MixPanel B) (σ : Times)
    (F : MixFocus C σ), B.z (C.tree σ) = B.p → F.Predict (physicalThermalSquare X.D B.p)

def MixLater : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (C : MixPanel B) (σ : Times)
    (F : MixFocus C σ), F.Late →
    let z := B.z (C.tree σ)
    MemLp (fun w : F.Ω => centeredSelf X.D z (standardSKMarkedCompression w.1)) 2 F.μ ∧
      (∫ w, (F.W w - centeredSelf X.D z (standardSKMarkedCompression w.1))^2 ∂F.μ) ≤ physicalThermalSquare X.D z

def MixSelect : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (C : MixPanel B), C.pivot ∈ C.R.freeSlots →
    ∀ τ : Times, ∃ a : MixName s, ∃ U : MixTree s, ∀ z, B.p < z →
      let σ := Function.update τ C.pivot z
      C.live σ → ∃ F : MixFocus C σ, F.Late ∧ F.label = a ∧
        (C.tree σ).trimKeep (B.keep a) = some U

def MixTrim : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (C : MixPanel B) (σ τ : Times)
    (F : MixFocus C σ) (G : MixFocus C τ), F.Late → G.Late → F.label = G.label →
    (C.tree σ).trimKeep (B.keep F.label) = (C.tree τ).trimKeep (B.keep G.label) →
      F.bridge = G.bridge

def MixPath (g : ℕ) : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (C : MixPanel B) (σ : Times)
    (F : MixFocus C σ), F.Late → ∀ (f : Level → ℝ) (K : ℝ),
    Measurable f → 0 ≤ K → (∀ z, |f z| ≤ K) →
    Integrable (fun z => f z * F.bridge z) X.mixTail ∧
      |∫ z, f z * F.bridge z ∂X.mixTail| ≤ K * (B.A + X.mixReserve g)

def MixPoint (g : ℕ) : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (C : MixPanel B) (σ : Times)
    (F : MixFocus C σ),
    let z := B.z (C.tree σ)
    let v := if (z:ℝ) < P.J.a/2 then X.mixReserve g else physicalThermalSquare X.D z
    (z ≤ B.p → |B.charge (C.tree σ)| ≤ B.A + v) ∧
    (F.Late → |B.charge (C.tree σ) - F.bridge z| ≤ B.A + v)

def MixInside (g c : ℕ) : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (C : MixPanel B),
    let K := Sides.price (depth s) c * B.cost g
    (C.pivot ∉ C.R.freeSlots → ∀ σ, C.clean σ → |C.term σ| ≤ K) ∧
    (C.pivot ∈ C.R.freeSlots → ∀ τ : Times,
      (∀ᵐ z ∂freeMeasure X.D, C.clean (Function.update τ C.pivot z)) →
      |∫ z, C.term (Function.update τ C.pivot z) ∂freeMeasure X.D| ≤ K)

def MixPanels (g c : ℕ) : Prop :=
  ∀ (s : History.Word) (B : MixRow X s) (C : MixPanel B),
    |C.price| ≤ Sides.price (depth s) c * B.cost g

def MixLimit (g c : ℕ) : Prop :=
  ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
    |X.mixed s e x| ≤ Sides.price (depth s) c * X.mixAllowance g s e x

end Sample

def MixedSlopeStatement : Prop :=
  PhysicalNormalizationStatement → SplitIntegralStatement → WeakSplitIntegralStatement →
    ∀ (P : Parameters) (X : Sample P), X.Charts → X.MixSlope
def MixedRightStatement : Prop :=
  PhysicalNormalizationStatement → ∀ (P : Parameters) (X : Sample P), X.Charts → X.MixRight
def MixedIdentityStatement : Prop :=
  MixedOrdersStatement → StrictExpansionStatement → ∀ (P : Parameters) (X : Sample P),
    X.Charts → X.MixSlope → X.MixRight → X.MixIdentity
def MixedPanelStatement : Prop :=
  PhysicalNormalizationStatement → ∃ c : ℕ, ∀ (P : Parameters) (X : Sample P),
    X.Charts → X.MixPanelData c
def MixedCountStatement : Prop :=
  PhysicalNormalizationStatement → ∃ c : ℕ, ∀ (P : Parameters) (X : Sample P),
    X.Charts → X.MixCount c
def MixedForkStatement : Prop :=
  ∀ (P : Parameters) (c : ℕ) (X : Sample P), X.Charts → X.MixPanelData c → X.MixFork
def MixedReadStatement : Prop :=
  ∀ (P : Parameters) (c : ℕ) (X : Sample P), X.Charts → X.MixPanelData c → X.MixFork → X.MixRead
def MixedSquareStatement : Prop :=
  SpineReadoutStatement → ∀ (P : Parameters) (c : ℕ) (X : Sample P),
    X.Charts → X.MixPanelData c → X.MixFork → X.MixRead → X.MixSquare
def MixedReachStatement : Prop :=
  ∀ (P : Parameters) (c : ℕ) (X : Sample P), X.Charts → X.MixPanelData c →
    X.MixFork → X.MixRead → X.MixReach
def MixedEarlierStatement : Prop :=
  ∀ (P : Parameters) (c : ℕ) (X : Sample P), X.Charts → X.MixPanelData c →
    X.MixFork → X.MixRead → X.MixReach → X.MixEarlier
def MixedEqualStatement : Prop :=
  ∀ (P : Parameters) (c : ℕ) (X : Sample P), X.Charts → X.MixPanelData c →
    X.MixFork → X.MixRead → X.MixReach → X.MixEqual
def MixedLaterStatement : Prop :=
  ∀ (P : Parameters) (c : ℕ) (X : Sample P), X.Charts → X.MixPanelData c →
    X.MixRead → X.MixLater
def MixedSelectStatement : Prop :=
  ∀ (P : Parameters) (c : ℕ) (X : Sample P), X.Charts → X.MixPanelData c →
    X.MixRead → X.MixReach → X.MixSelect
def MixedTrimStatement : Prop :=
  ∀ (P : Parameters) (c : ℕ) (X : Sample P), X.Charts → X.MixPanelData c →
    X.MixRead → X.MixTrim
def MixedBudgetStatement : Prop :=
  ∀ (P : Parameters) (d : ℕ), ∃ g : ℕ, Along P fun X => X.Geo d → X.Charts → X.MixBudget g
def MixedLocalStatement : Prop :=
  ∀ h : ℕ, ∃ c : ℕ, ∀ (P : Parameters) (X : Sample P),
    X.Charts → X.Thermal h → X.MixLocal c
def MixedPathStatement : Prop :=
  ∀ (P : Parameters) (g : ℕ) (X : Sample P), X.MixBudget g → X.MixRead →
    X.MixSquare → X.MixPath g
def MixedPointStatement : Prop :=
  ∀ (P : Parameters) (g : ℕ) (X : Sample P), X.MixBudget g → X.MixRead →
    X.MixSquare → X.MixEarlier → X.MixEqual → X.MixLater → X.MixPoint g
def MixedInsideStatement : Prop :=
  PhysicalNormalizationStatement → ∀ c : ℕ, ∃ d : ℕ,
    ∀ (P : Parameters) (g : ℕ) (X : Sample P), X.Charts → X.MixBudget g →
    X.MixPanelData c → X.MixPoint g → X.MixSelect → X.MixTrim → X.MixPath g → X.MixInside g d
def MixedPanelsStatement : Prop :=
  PhysicalNormalizationStatement → ∀ (P : Parameters) (g c d : ℕ) (X : Sample P),
    X.Charts → X.MixPanelData c → X.MixInside g d → X.MixPanels g d
def MixedLimitStatement : Prop :=
  PhysicalNormalizationStatement → ∀ (P : Parameters) (a d : ℕ), ∃ c : ℕ,
    ∀ (g : ℕ) (X : Sample P), X.MixIdentity → X.MixRight → X.MixCount a →
    X.MixPanels g d → X.MixLimit g c

def MixedStatement : Prop := Uniform fun X C => X.Absolute X.mixed C

end
end SKSharp.Low
