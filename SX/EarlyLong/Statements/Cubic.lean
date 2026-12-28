module
public import SX.EarlyLong.Tests.Geometry
public import SX.EarlyLong.Tests.Cubic
public import HeatCubicPanelSigned
public import HeatCubicRunActual
public import HeatLowerPairPrices
public import HeatMomentExpansion
public import KNamedScalarCumulantMove
public import KScalarTreeSlope
public import ShortMixedStampedRun
public import UQScalarOddBound
public import SKUpper.Route.Marked.ThirdNativeMixedRankPrice

@[expose] public section
open Filter MeasureTheory Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
namespace SKSharp.EL
noncomputable section
open UpperFlank Heat Heat.Sites Heat.MarkedNames Heat.Placement Cavity

def CubicStatement : Prop :=
  Uniform fun x b => Paid x.η (fun q => x.s.term 6 q + x.s.rest q) (b / x.s.M)

def cubeThird (s : Site) (z : Level) := momentPower s.D z .overlap 3
def cubeFourth (s : Site) (z : Level) := momentPower s.D z .overlap 4
def cubeRoot (s : Site) (z : Level) := cubeThird s z ^ (1/3:ℝ)
def cubeGain (s : Site) (z : Level) := cdf s.D z + (varianceMap s.D z : ℝ)
def cubeSingle (s : Site) (v : ℝ) (z : Level) :=
  if v ≤ cdf s.D z then cubeThird s z else cubeGain s z * cubeThird s z

structure CubicBudget (s : Site) (v B : ℝ) : Prop where
  pos : 0 ≤ B
  inv : (s.D.N : ℝ)⁻¹ ≤ B
  first : Paid (freeMeasure s.D) (cubeRoot s) (B ^ (1/3:ℝ))
  second : Paid (freeMeasure s.D) (fun z => cubeRoot s z ^ 2) (B ^ (2/3:ℝ))
  third : Paid (freeMeasure s.D) (cubeSingle s v) B
  fourth : Paid (freeMeasure s.D) (cubeFourth s) B

def cubeCoeff (R : ℝ) := (1+R) + 4*(1+4*R)*(1+R)
def cubeLog (s : Site) (R : ℝ) :=
  (((R+R+2)/Real.log 2+2)*(6*(1+R))*s.L^(R+1)) ^ (3/2:ℝ)
def cubeBudgetAt (s : Site) (R c d : ℝ) :=
  (s.D.N:ℝ)⁻¹ + (cubeCoeff R + cubeLog s R)*(rate s c / s.M) + rate s d / s.M

def CubicWidthStatement : Prop :=
  ∀ β R far : ℝ, 1 < β → 1 ≤ R → ∀ x : Band β R far,
    x.Δ / bandValue x.s.D.s x.i ≤ R

def CubicLowStatement : Prop :=
  ∀ β R far : ℝ, 1 < β → 1 ≤ R → ∀ x : Band β R far,
    let s := x.s
    let v := bandValue s.D.s x.i
    x.Δ / v ≤ R → ∀ c : ℝ, 0 < c →
    (∀ t : ℝ, 0 < t → (∫ z in {z | t ≤ cdf s.D z}, cubeThird s z ∂freeMeasure s.D) ≤
      rate s c * (1+x.Δ/t) / s.M) →
    Paid (freeMeasure s.D) (cubeSingle s v) (cubeCoeff R * (rate s c / s.M))

def CubicMomentsStatement : Prop :=
  ∀ β R far : ℝ, 1 < β → 1 ≤ R → ∀ x : Band β R far,
    let s := x.s
    let v := bandValue s.D.s x.i
    ∀ c d : ℝ, 0 < c → 0 < d →
    Paid (freeMeasure s.D) (cubeSingle s v) (cubeCoeff R * (rate s c / s.M)) →
    (∀ j, (∫ z in cdfBand s.D j, cubeThird s z ∂freeMeasure s.D) ≤
      rate s c * (1+x.Δ / bandValue s.D.s j) / s.M) →
    (∫ z, cubeFourth s z ∂freeMeasure s.D) ≤ rate s d / s.M →
    CubicBudget s v (cubeBudgetAt s R c d)

abbrev CubicName := Name (JointName 0)
abbrev CubicTree := CompactTree CubicName
def cubeLeft : JointName 0 := (none,false)
def cubeRight : JointName 0 := (none,true)
def cubeObserved := pair cubeLeft cubeRight
def cubeWeights (s : Site) := CompactWeights.ofFree s.D.s (freeMeasure s.D)

structure CubicRoute where
  p : Level
  A : Labels
  tape : List (CubicName × Level)
  R : Route CubicName
  card : A.card = 3
  names : tape.map Prod.fst = tags marks A
  unused : Unused 0 (jointTree (emptyTimes p)) tape
  placed : R ∈ routes 0 tape (jointTree (emptyTimes p))

def cubeSlots (p : Level) (l : List Level) := insert p l.toFinset
def cubeMeet (U : CubicTree) (i : ℕ) := U.sharedLevel (mark i false) (mark i true)
def cubeLive (U : CubicTree) (A : Labels) :=
  ∀ i ∈ A, ¬U.shareLeaf (mark i false) (mark i true)

namespace CubicRoute
variable (r : CubicRoute)
abbrev list := r.R.freeSlots
abbrev slots := cubeSlots r.p r.list
def good (σ : Times) := σ 0 = 0 ∧ σ r.p = r.p ∧ Set.InjOn σ (↑r.slots : Set Level)
def tree (σ : Times) := r.R.tree.retimeClocks σ
def joined (σ : Times) (z : Level) :=
  ∃ u k, Draw.join u k ∈ r.R.draws ∧ σ u = z
def factor (s : Site) (σ : Times) :=
  r.R.multiplier (cubeWeights s) σ * scalarFactor s.Q s.D.profile.val cubeObserved r.A (r.tree σ)
def panel (s : Site) :=
  r.R.panel (cubeWeights s)
    (endpointCubicTest s.D s.time.1 s.Q id (fun _ => 1) cubeObserved r.A)
end CubicRoute

structure CubicShape (r : CubicRoute) (σ : Times) : Prop where
  order : (r.tree σ).orderedForks
  names : (r.tree σ).labels = (active r.A).val
  size : (r.tree σ).size ≤ 18
  once : ((r.tree σ).windowForks univ).Nodup
  slots : ∀ z ∈ (r.tree σ).forkNodes, ∃ u ∈ r.slots, σ u = z
  old : (r.tree σ).sharedLevel (.inl cubeLeft) (.inl cubeRight) = r.p

def CubicTapesStatement : Prop :=
  ∀ (s : Site) (r : CubicRoute), prescribedOriginal s.D r.p →
    r.list.Nodup ∧ r.p ∉ r.list ∧ r.list.length ≤ 6 ∧
    SlotsAE (freeMeasure s.D) r.good r.list id

def CubicShapeStatement : Prop :=
  ∀ (s : Site) (r : CubicRoute), prescribedOriginal s.D r.p →
    ∀ σ : Times, r.good σ → r.R.allowed σ → CubicShape r σ

def cubeFork (z : Level) (B C : CubicTree) : CubicTree := .fork z (.cons B (.cons C .nil))

def CubicArityStatement : Prop :=
  ∀ (r : CubicRoute) (σ : Times) (z : Level), r.good σ →
    z ∈ (r.tree σ).forkNodes → z ≠ r.p → ¬r.joined σ z →
    ∃ (S : Spine CubicName) (B C : CubicTree), r.tree σ = S.plug (cubeFork z B C)

def cubeSide (A : Labels) (T : CubicTree) : Prop :=
  T.labels.Nodup ∧
  ((Sum.inl cubeLeft : CubicName) ∈ T.labels ↔ (Sum.inl cubeRight : CubicName) ∈ T.labels) ∧
  ∀ i ∈ A, (mark i false ∈ T.labels ↔ mark i true ∉ T.labels)

def CubicSidesStatement : Prop :=
  ∀ (r : CubicRoute) (σ : Times), CubicShape r σ →
    ∀ z : Level, z < r.p → cubeLive (r.tree σ) r.A → (∀ i ∈ r.A, cubeMeet (r.tree σ) i = z) →
    ∀ (S : Spine CubicName) (B C : CubicTree), r.tree σ = S.plug (cubeFork z B C) →
      cubeSide r.A B ∧ cubeSide r.A C

def cubeOdd (T : CubicTree) (K : CubicName → Bool) :=
  Odd (Scalar.selectTreeMarks K T).labels.card

def CubicMaskStatement : Prop :=
  ∀ (A : Labels) (B : CubicTree), cubeSide A B →
    ∀ (b : Bool) (J : Labels), J ⊆ A → Odd J.card →
      cubeOdd B (siteMask cubeLeft cubeRight b J)

def CubicBranch (β : ℝ) : Prop :=
  ∀ t : ℝ, t ∈ Ioc 0 β → ∀ (μ : Paper.ParisiMeasure) (a : Level) (K : CubicName → Bool)
    (B : CubicTree), B.size ≤ 18 → cubeOdd B K →
    ∀ y, |Scalar.maskedScalarTree t μ a K B y| ≤ Scalar.scalarTreeSlopeCap β 18 * |y|

def CubicOddStatement : Prop := ∀ β : ℝ, 1 < β → CubicBranch β

def cubeOddCap (β : ℝ) :=
  (Scalar.scalarTreeSlopeCap β 18)^2 * Thermal.scalarFieldSquareConstant β

def CubicCutStatement : Prop :=
  ∀ β : ℝ, 1 < β → CubicBranch β → ∀ s : Site, s.D.β = β →
    ∀ (r : CubicRoute) (σ : Times), CubicShape r σ →
    ∀ (z : Level) (S : Spine CubicName) (B C : CubicTree),
    r.tree σ = S.plug (cubeFork z B C) →
    ∀ (b : Bool) (J : Labels), J ⊆ r.A →
    let K := siteMask cubeLeft cubeRight b J
    cubeOdd B K → cubeOdd C K →
      |s.Q.m s.D.profile.val cubeObserved b J (r.tree σ)| ≤
        cubeOddCap β * (varianceMap s.D z : ℝ)

def CubicCumulantStatement : Prop :=
  ∀ (s : Site) (A : Labels) (U : CubicTree), A.card = 3 →
    ∀ ε : ℝ, 0 ≤ ε →
    (∀ (b : Bool) (J : Labels), J ⊆ A → Odd J.card →
      |s.Q.m s.D.profile.val cubeObserved b J U| ≤ ε) →
    |scalarFactor s.Q s.D.profile.val cubeObserved A U| ≤ cumulantMoveCap 3 * ε

def cubePanelCap (β : ℝ) :=
  (19:ℝ)^6 * (2^16 + cumulantMoveCap 3 * cubeOddCap β)

def CubicWeightsStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ (s : Site) (r : CubicRoute) (σ : Times),
    |r.factor s σ| ≤ cubePanelCap β ∧
    ∀ z : Level, (¬r.joined σ z →
      |scalarFactor s.Q s.D.profile.val cubeObserved r.A (r.tree σ)| ≤
        cumulantMoveCap 3 * (cubeOddCap β * (varianceMap s.D z : ℝ))) →
    |r.factor s σ| ≤ cubePanelCap β * cubeGain s z

def CubicHolderStatement : Prop :=
  ∀ (s : Site) (r : CubicRoute) (σ : Times), CubicShape r σ →
    cubeLive (r.tree σ) r.A →
    |productMoment s.D s.time.1 (fun _ => 1) r.A (r.tree σ)| ≤
      ∏ i ∈ r.A, cubeRoot s (cubeMeet (r.tree σ) i)

def cubeMixed (s : Site) (u t : Level) (σ : Times) :=
  (cubeRoot s (σ u))^2 * cubeRoot s (σ t)

def cubeEnvelope (s : Site) (v : ℝ) (p : Level) (l : List Level) (σ : Times) :=
  ∑ u ∈ cubeSlots p l,
    (cubeSingle s v (σ u) + ∑ t ∈ (cubeSlots p l).erase u, cubeMixed s u t σ)

def CubicMixedStatement : Prop :=
  ∀ (s : Site) (v : ℝ) (r : CubicRoute) (σ : Times), CubicShape r σ →
    cubeLive (r.tree σ) r.A → (¬∃ z, ∀ i ∈ r.A, cubeMeet (r.tree σ) i = z) →
    (∏ i ∈ r.A, cubeRoot s (cubeMeet (r.tree σ) i)) ≤ cubeEnvelope s v r.p r.list σ

def CubicPanelStatement : Prop :=
  ∀ (s : Site) (v : ℝ) (r : CubicRoute), v ≤ cdf s.D r.p →
    ∀ σ : Times, r.good σ → r.R.allowed σ → CubicShape r σ →
    ∀ K : ℝ, 0 ≤ K → |r.factor s σ| ≤ K →
    (∀ z ∈ (r.tree σ).forkNodes, z < r.p → cubeLive (r.tree σ) r.A →
      (∀ i ∈ r.A, cubeMeet (r.tree σ) i = z) → |r.factor s σ| ≤ K * cubeGain s z) →
    (cubeLive (r.tree σ) r.A →
      |productMoment s.D s.time.1 (fun _ => 1) r.A (r.tree σ)| ≤
        ∏ i ∈ r.A, cubeRoot s (cubeMeet (r.tree σ) i)) →
    (cubeLive (r.tree σ) r.A → (¬∃ z, ∀ i ∈ r.A, cubeMeet (r.tree σ) i = z) →
      (∏ i ∈ r.A, cubeRoot s (cubeMeet (r.tree σ) i)) ≤ cubeEnvelope s v r.p r.list σ) →
    |r.panel s σ| ≤ K * cubeEnvelope s v r.p r.list σ

def CubicPairStatement : Prop :=
  ∀ (s : Site) (v B : ℝ), CubicBudget s v B →
    ∀ (p : Level) (l : List Level), l.Nodup → p ∉ l →
    ∀ u ∈ cubeSlots p l, ∀ t ∈ (cubeSlots p l).erase u,
      Regular (cubeMixed s u t) ∧
      integrateSlots (freeMeasure s.D) (cubeMixed s u t) l id ≤ B + cubeThird s p

def CubicEnvelopeStatement : Prop :=
  ∀ (s : Site) (v B : ℝ), CubicBudget s v B →
    ∀ (p : Level) (l : List Level), l.Nodup → p ∉ l → l.length ≤ 6 → v ≤ cdf s.D p →
    (∀ u ∈ cubeSlots p l, ∀ t ∈ (cubeSlots p l).erase u,
      Regular (cubeMixed s u t) ∧
      integrateSlots (freeMeasure s.D) (cubeMixed s u t) l id ≤ B + cubeThird s p) →
    Regular (cubeEnvelope s v p l) ∧ (∀ σ, 0 ≤ cubeEnvelope s v p l σ) ∧
      integrateSlots (freeMeasure s.D) (cubeEnvelope s v p l) l id ≤ 49*(B + cubeThird s p)

def CubicIntegralStatement : Prop :=
  ∀ (s : Site) (r : CubicRoute) (F : Times → ℝ) (K Y : ℝ),
    0 ≤ K → Regular F → (∀ σ, 0 ≤ F σ) →
    integrateSlots (freeMeasure s.D) F r.list id ≤ Y →
    SlotsAE (freeMeasure s.D) r.good r.list id →
    (∀ σ : Times, r.good σ → r.R.allowed σ → |r.panel s σ| ≤ K * F σ) →
    Regular (r.panel s) ∧ |integrateSlots (freeMeasure s.D) (r.panel s) r.list id| ≤ K*Y

def CubicPoolStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∀ s : Site, s.D.β = β →
    ∀ p : Level, prescribedOriginal s.D p → ∀ Y : ℝ, 0 ≤ Y →
    (∀ r : CubicRoute, r.p = p →
      Regular (r.panel s) ∧ |integrateSlots (freeMeasure s.D) (r.panel s) r.list id| ≤
        cubePanelCap β * (49*Y)) →
    |s.term 6 p| ≤ C*Y

def cubeTaylorCost (s : Site) (p : Level) :=
  let T := jointTree (emptyTimes p)
  let f := s.Q.pairCost s.D.profile.val 4
  CompactRow.weightedRemainder 3 T.leafCount
    (CompactRow.momentConstant (scalarSpeed s.D) 1 3 T.leafCount)
    (T.charge f + ∫ z, f z ∂freeMeasure s.D) +
    siteBudget s.Q (freeMeasure s.D) 3 T.size
      (siteError s.Q s.D.profile.val (fun _ => 1) (fun _ => 1) T)

def CubicTaylorStatement : Prop :=
  ∀ (s : Site) (p : Level), prescribedOriginal s.D p →
    Integrable (s.Q.pairCost s.D.profile.val 4) (freeMeasure s.D) ∧
      |s.rest p| ≤ cubeTaylorCost s p

def CubicRestorationStatement : Prop :=
  JointGrowthStatement → ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∀ s : Site, s.D.β = β →
    ∀ B : ℝ, (s.D.N:ℝ)⁻¹ ≤ B → Paid (freeMeasure s.D) (cubeFourth s) B →
    Integrable (s.Q.pairCost s.D.profile.val 4) (freeMeasure s.D) →
    ∀ p : Level, prescribedOriginal s.D p → cubeTaylorCost s p ≤ C * (B + cubeFourth s p)

def CubicMeasStatement : Prop :=
  ExpandStatement → ∀ s : Site,
    AEStronglyMeasurable (s.term 6) (freeMeasure s.D) ∧ AEStronglyMeasurable s.rest (freeMeasure s.D)

def CubicChargeStatement : Prop :=
  ∀ β R far : ℝ, ∀ x : Band β R far,
    let s := x.s
    let v := bandValue s.D.s x.i
    ∀ B C E : ℝ, CubicBudget s v B → 0 < C → 0 < E →
    AEStronglyMeasurable (s.term 6) (freeMeasure s.D) →
    AEStronglyMeasurable s.rest (freeMeasure s.D) →
    (∀ p : Level, prescribedOriginal s.D p → v ≤ cdf s.D p → |s.term 6 p| ≤ C*(B + cubeThird s p)) →
    (∀ p : Level, prescribedOriginal s.D p → |s.rest p| ≤ E*(B + cubeFourth s p)) →
    Paid x.η (fun p => s.term 6 p + s.rest p) (2*(C+E)*B)

def CubicScaleStatement : Prop :=
  ∀ β R : ℝ, 1 < β → 1 ≤ R → ∀ c d C E : ℝ, 0 < c → 0 < d → 0 < C → 0 < E →
    ∃ k : ℝ, 1 ≤ k ∧ ∀ s : Site, s.D.β = β →
      2*(C+E)*cubeBudgetAt s R c d ≤ rate s k / s.M

def CubicPointStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∀ s : Site, s.D.β = β →
    ∀ (v : ℝ) (r : CubicRoute), prescribedOriginal s.D r.p → v ≤ cdf s.D r.p →
    ∀ σ : Times, r.good σ → r.R.allowed σ →
      |r.panel s σ| ≤ cubePanelCap β * cubeEnvelope s v r.p r.list σ

def CubicTermStatement : Prop :=
  ∀ β : ℝ, 1 < β → ∃ C : ℝ, 0 < C ∧ ∀ s : Site, s.D.β = β →
    ∀ v B : ℝ, CubicBudget s v B → ∀ p : Level, prescribedOriginal s.D p → v ≤ cdf s.D p →
      |s.term 6 p| ≤ C*(B + cubeThird s p)

end
end SKSharp.EL
