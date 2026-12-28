module
public import SX.Lower.Statements.Costs
public import HeatCubicRunActual
public import HeatCubicIntegratedBudget
public import HeatShiftPanelIntegrate
public import HeatCombAssigned
public import HeatTwoAssignments
public import HeatTwoCoefficient

@[expose] public section
open MeasureTheory Filter Set SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical
namespace SKSharp.Low
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Cavity Heat.CompactRow Heat.Placement LowerFork

variable {P : Parameters} {Z : Type} [MeasurableSpace Z]

def FreshDeltaStatement : Prop := Uniform fun X C => X.Difference X.fresh C
def FreshSquareStatement : Prop := Uniform fun X C =>
  Bill X.square (Sample.delta (X.fresh [] false)) (2^C*X.r^3)
def FreshRegularStatement : Prop :=
  ∀ (P : Parameters) (G : ℕ) (X : Sample P), X.Geo G → X.Charts →
    ∀ s : History.Word, depth s ≤ X.d → ∀ e, Integrable (X.fresh s e) X.χ

namespace Sample
variable (X : Sample P)

def cubicWeights := CompactWeights.ofFree X.D.s (freeMeasure X.D)
def cubicCap := (Real.sqrt X.r)⁻¹
def cubicRange (_X : Sample P) := {z : Level | (z:ℝ) ≤ P.J.q}
def cubicMoment (i : ℕ) := ∫ q, evenReplicaCharge X.D i q ∂freeMeasure X.D
def cubicYoung := ∫ q, cubicYoungCharge X.D (Real.sqrt X.r) q ∂freeMeasure X.D

structure CubicBudget (H : ℝ) (C : ℕ) : Prop where
  positive : 0 < H
  support : ∀ᵐ q ∂freeMeasure X.D, q ∈ X.cubicRange
  tail : ∀ q ∈ X.cubicRange,
    (replicaLaw X.D q).real {z | H*Real.sqrt X.r < |centeredOverlap X.D q z|} ≤ X.r^20
  young : X.cubicCap*X.cubicYoung ≤ 2^C*(defect X.D + X.r^3)
  change : X.cubicCap*(H*Real.sqrt X.r*X.cubicMoment 1 +
      Real.sqrt (X.cubicMoment 1)*Real.sqrt (X.cubicMoment 2)) ≤ 2^C*(defect X.D + X.r^3)

def cubicRun {O : Type} [Fintype O] (a b : O) (G : (O → Configuration X.D.N) → ℝ)
    (A : Labels) (T : CompactTree (Name O)) :=
  T.run X.cubicWeights 0 (tags marks A) fun U =>
    if ∀ i ∈ A, U.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true) ∉ T.forkNodes then
      scalarFactor X.Q X.D.profile.val (pair a b) A U * productMoment X.D X.ht.1 G A U
    else 0

def cubicRoute {O : Type} [Fintype O] (a b : O) (G : (O → Configuration X.D.N) → ℝ)
    (A : Labels) (R : Route (Name O)) (σ : Times) :=
  integrateSlots (freeMeasure X.D) (R.panel X.cubicWeights
    (endpointCubicTest X.D X.ht.1 X.Q id G (pair a b) A)) R.freeSlots σ

def cubicStep (q t : Level) (K : ℝ) : Prop :=
  |X.cubicWeights.left q-X.cubicWeights.left t| ≤ K ∧
  |X.cubicWeights.right q-X.cubicWeights.right t| ≤ K ∧
  |(X.Q.levelClock t:ℝ)-X.Q.levelClock q| ≤ K

end Sample

def CubicFresh {O : Type} (A : Labels) (R : Route (Name O)) :=
  ∀ i ∈ A, R.tree.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true) ∈ R.freeSlots

structure CubicScan (X : Sample P) (μ : Measure Z) (f : Z → ℝ) (j D : ℕ) where
  k : ℕ
  size : k ≤ j+1
  finite : IsFiniteMeasure μ
  mass : μ.real univ ≤ 1
  int : Integrable f μ
  e : ℝ
  cost : e * (defect X.D + X.r^3) ≤ Sides.price j D * X.r^3
  u : Z → Fin k → Level
  q : Z → Level
  t : Z → Level
  lo : Z → Level
  hi : Z → Level
  G : Z → JointTest k X.D.N
  mu : Measurable u
  mq : Measurable q
  mt : Measurable t
  ml : Measurable lo
  mh : Measurable hi
  mg : ∀ w, Measurable fun x => G x w
  ignore : ∀ x, IgnoresMovingPair (D := X.D) (G x) (none,false) (none,true)
  occupy : ∀ p, μ.real {x | p ∈ Icc (lo x) (hi x)} ≤ e
  valid : ∀ᵐ x ∂μ, q x ≤ t x ∧ t x ∈ Icc (lo x) (hi x) ∧ q x ∈ Icc (lo x) (hi x) ∧
    (∀ i, u x i ∈ Icc (lo x) (hi x)) ∧ X.cubicStep (q x) (t x) (Sides.price j D*e) ∧
    ∀ p ∈ ({q x,t x} : Set Level), (u x,p) ∈ jointDomain X.D k (· < ·) ∧
      jointExpect X.D X.ht.1 (jointTree (u x,p)) (fun w => |G x w|^21) ≤ Sides.price j D
  value : ∀ᵐ x ∂μ,
    |f x| = |poolAverage (Finset.range 4) 3 (fun A => (X.Q.alpha/2)^A.card *
      (X.cubicRun (none,false) (none,true) (G x) A (jointTree (u x,t x)) -
       X.cubicRun (none,false) (none,true) (G x) A (jointTree (u x,q x)))) /
        (Nat.factorial 3 : ℝ)|

variable {X : Sample P} {μ : Measure Z} {f : Z → ℝ} {j D : ℕ} {A : Labels}

namespace CubicScan
variable (Y : CubicScan X μ f j D)

def screen (x : Z) : JointTest Y.k X.D.N := fun w => SKUpper.clip X.cubicCap (Y.G x w)
def diff (g : Z → JointTest Y.k X.D.N) (A : Labels) (x : Z) :=
  X.cubicRun (none,false) (none,true) (g x) A (jointTree (Y.u x,Y.t x)) -
  X.cubicRun (none,false) (none,true) (g x) A (jointTree (Y.u x,Y.q x))

end CubicScan

structure CubicStamp (Y : CubicScan X μ f j D) (A : Labels) where
  p : Level
  bs : Observations (Name (JointName Y.k))
  length : bs.length = Y.k
  slots : List (Name (JointName Y.k) × Level)
  panel : CombPanel (none,false) (none,true) p 0 bs slots A
  arity : slots.length = 6
  Ξ : Z → Times
  motion : ShiftMotion 0 p (historyTree (none,false) (none,true) p bs)
    μ Ξ Y.t Y.lo Y.hi Y.e
  move : ∀ x, ShiftAt 0 p (historyTree (none,false) (none,true) p bs)
      (Ξ x) (Y.t x) (Y.lo x) (Y.hi x) → X.cubicStep (Ξ x p) (Y.t x) (Sides.price j D*Y.e)
  chart : ∀ᵐ x ∂μ,
    let T := historyTree (none,false) (none,true) p bs
    let σ := rootPanelAt 0 T (Ξ x) id
    T.retimeClocks σ = jointTree (Y.u x,Y.q x) ∧
    T.retimeClocks (Function.update σ p (Y.t x)) = jointTree (Y.u x,Y.t x)

namespace CubicStamp
variable {Y : CubicScan X μ f j D} (S : CubicStamp Y A)
abbrev tree := historyTree (none,false) (none,true) S.p S.bs
def allRoutes := routes 0 S.slots S.tree
def amp := (1+(1+((S.tree.size+2*S.slots.length:ℕ):ℝ))*2)^S.slots.length * cumulantBound A
def amount (R : Route (Name (JointName Y.k))) (x : Z) :=
  integrateSlots (freeMeasure X.D) (fun σ =>
    |signedShiftPanel X.D X.ht.1 X.Q X.cubicWeights Y.screen (pair (none,false) (none,true))
      A 0 S.p S.tree R S.Ξ Y.t X.cubicRange (x,σ)|) R.freeSlots id

def change (R : Route (Name (JointName Y.k))) (Δ : ℝ) :=
  ∀ x, ShiftAt 0 S.p S.tree (S.Ξ x) (Y.t x) (Y.lo x) (Y.hi x) → ∀ σ : Times,
    let u := rootPanelAt 0 S.tree (S.Ξ x) σ
    let v := Function.update u S.p (Y.t x)
    StrictAt (u 0) (R.tree.retimeClocks u) → StrictAt (v 0) (R.tree.retimeClocks v) →
    |panelCoefficient X.D X.Q (none,false) (none,true) A R v -
      panelCoefficient X.D X.Q (none,false) (none,true) A R u| ≤ Δ

end CubicStamp

def CubicBudgetStatement : Prop :=
  GeometryStatement → Uniform fun X C => ∃ H, X.CubicBudget H C

def CubicRowStatement : Prop :=
  NormalizeStatement → FreshRegularStatement → ∀ (P : Parameters) (B G : ℕ), ∃ D : ℕ,
    ∀ X : Sample P, X.Geo G → X.Charts → X.Moments B → X.Square →
    ∀ s : History.Word, s.length < X.d →
      Nonempty (CubicScan X X.χ (History.increment (X.fresh (row s))) s.length D)

def CubicSquareStatement : Prop :=
  NormalizeStatement → FreshRegularStatement → ∀ (P : Parameters) (G : ℕ), ∃ D : ℕ,
    ∀ X : Sample P, X.Geo G → X.Charts → X.Square →
      Nonempty (CubicScan X X.square (Sample.delta (X.fresh [] false)) 0 D)

def CubicStampStatement : Prop :=
  ∀ (P : Parameters) (X : Sample P) (Z : Type) [MeasurableSpace Z] (μ : Measure Z)
    (f : Z → ℝ) (j D : ℕ) (Y : CubicScan X μ f j D) (A : Labels), A.card = 3 →
      Nonempty (CubicStamp Y A)

def CubicClipStatement : Prop :=
  NormalizeStatement → ∀ (P : Parameters) (D : ℕ), ∃ C : ℕ,
    ∀ (X : Sample P) (Z : Type) [MeasurableSpace Z] (μ : Measure Z)
      (f : Z → ℝ) (j : ℕ) (Y : CubicScan X μ f j D) (A : Labels), A.card = 3 →
        ∀ᵐ x ∂μ, |Y.diff Y.G A x - Y.diff Y.screen A x| ≤ Sides.price j C*X.r^3

def CubicGateStatement : Prop :=
  NormalizeStatement → ∀ (P : Parameters) (X : Sample P)
    (O : Type) [Fintype O] (a b : O) (G : (O → Configuration X.D.N) → ℝ)
    (p q : Level) (bs : Observations (Name O)) (slots : List (Name O × Level)) (A : Labels),
    A.card = 3 → CombPanel a b p q bs slots A → ∀ σ : Times, Assigned a b p q bs σ →
      X.cubicRun a b G A ((historyTree a b p bs).retimeClocks σ) =
      ((routes q slots (historyTree a b p bs)).map fun R =>
        if CubicFresh A R then X.cubicRoute a b G A R σ else 0).sum

def CubicPullStatement : Prop :=
  NormalizeStatement → CubicGateStatement →
  ∀ (P : Parameters) (X : Sample P) (H : ℝ) (B : ℕ), X.CubicBudget H B →
  ∀ (Z : Type) [MeasurableSpace Z] (μ : Measure Z) (f : Z → ℝ)
    (j D : ℕ) (Y : CubicScan X μ f j D) (A : Labels), A.card = 3 → ∀ S : CubicStamp Y A,
    ∀ᵐ x ∂μ, |Y.diff Y.screen A x| ≤
      (S.allRoutes.map fun R => if CubicFresh A R then S.amount R x else 0).sum

def CubicCountStatement : Prop :=
  ∀ (P : Parameters) (D : ℕ), ∃ K : ℕ,
  ∀ (X : Sample P) (Z : Type) [MeasurableSpace Z] (μ : Measure Z) (f : Z → ℝ)
    (j : ℕ) (Y : CubicScan X μ f j D) (A : Labels), A.card = 3 → ∀ S : CubicStamp Y A,
      (S.allRoutes.length:ℝ) ≤ Sides.price j K ∧ S.amp ≤ Sides.price j K ∧
      ∀ R ∈ S.allRoutes, R.freeSlots.length ≤ 6

def CubicCoefficientStatement : Prop :=
  NormalizeStatement → ∀ (P : Parameters) (D : ℕ), ∃ K : ℕ,
  ∀ (X : Sample P) (Z : Type) [MeasurableSpace Z] (μ : Measure Z) (f : Z → ℝ)
    (j : ℕ) (Y : CubicScan X μ f j D) (A : Labels), A.card = 3 → ∀ S : CubicStamp Y A,
      ∀ R ∈ S.allRoutes, S.change R (Sides.price j K * Y.e)

def Sample.cubicCost (X : Sample P) (H e K Δ : ℝ) :=
  let U := X.cubicCap
  (e*6*(2*(K*U)) + Δ*U)*(3*X.cubicYoung) +
  K*(48*U*e*(H*Real.sqrt X.r*X.cubicMoment 1 +
    Real.sqrt (X.cubicMoment 1)*Real.sqrt (X.cubicMoment 2))) + K*(96*U*X.r^20)

def CubicPanelStatement : Prop :=
  NormalizeStatement → ∀ (P : Parameters) (X : Sample P) (H : ℝ) (B : ℕ), X.CubicBudget H B →
  ∀ (Z : Type) [MeasurableSpace Z] (μ : Measure Z) (f : Z → ℝ)
    (j D : ℕ) (Y : CubicScan X μ f j D) (A : Labels), A.card = 3 → ∀ S : CubicStamp Y A,
    ∀ R ∈ S.allRoutes, CubicFresh A R → R.freeSlots.length ≤ 6 →
    ∀ K Δ : ℝ, S.amp ≤ K → 0 ≤ Δ → S.change R Δ →
      Bill μ (S.amount R) (X.cubicCost H Y.e K Δ)

def CubicRateStatement : Prop :=
  ∀ (P : Parameters) (B D K V : ℕ), ∃ C : ℕ,
    ∀ (X : Sample P) (H : ℝ), X.CubicBudget H B → ∀ (j : ℕ) (e : ℝ), 0 ≤ e →
    e*(defect X.D + X.r^3) ≤ Sides.price j D*X.r^3 →
    X.cubicCost H e (Sides.price j K) (Sides.price j V*e) ≤ Sides.price j C*X.r^3

def CubicSumStatement : Prop :=
  NormalizeStatement → ∀ (P : Parameters) (D M K C : ℕ), ∃ N : ℕ,
  ∀ (X : Sample P) (Z : Type) [MeasurableSpace Z] (μ : Measure Z) (f : Z → ℝ)
    (j : ℕ) (Y : CubicScan X μ f j D),
    (∀ (A : Labels), A.card = 3 → ∃ S : CubicStamp Y A,
      (S.allRoutes.length:ℝ) ≤ Sides.price j K ∧
      (∀ R ∈ S.allRoutes, CubicFresh A R → Bill μ (S.amount R) (Sides.price j C*X.r^3)) ∧
      (∀ᵐ x ∂μ, |Y.diff Y.G A x - Y.diff Y.screen A x| ≤ Sides.price j M*X.r^3) ∧
      (∀ᵐ x ∂μ, |Y.diff Y.screen A x| ≤
        (S.allRoutes.map fun R => if CubicFresh A R then S.amount R x else 0).sum)) →
    Bill μ f (Sides.price j N*X.r^3)

def CubicScanStatement : Prop :=
  ∀ (P : Parameters) (B D : ℕ), ∃ C : ℕ,
  ∀ (X : Sample P) (H : ℝ), X.CubicBudget H B →
  ∀ (Z : Type) [MeasurableSpace Z] (μ : Measure Z) (f : Z → ℝ)
    (j : ℕ), CubicScan X μ f j D → Bill μ f (Sides.price j C*X.r^3)

end
end SKSharp.Low
