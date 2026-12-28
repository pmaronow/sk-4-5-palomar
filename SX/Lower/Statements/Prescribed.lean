module
public import SX.Lower.Statements.Costs
public import HeatCubicWeightedNamed
public import HeatFarSelection
public import HeatFarFubini
public import HeatCombPanel

@[expose] public section
open MeasureTheory Filter Set SKUpper
open scoped Classical
namespace SKSharp.Low
noncomputable section
open Heat Heat.Sites Heat.CompactShape Heat.CompactTree Heat.MarkedNames Heat.Placement Cavity LowerFork

abbrev PName (s : History.Word) := Name (JointName s.length)
abbrev PTree (s : History.Word) := CompactTree (PName s)
abbrev PList (s : History.Word) := List (PName s × Level)
abbrev Index (s : History.Word) := Option (Fin s.length)

def press (ν : Measure Level) (K : Level → Level → ℝ) :=
  (∫ q, K q q ∂ν) + ∫ q, ∫ z, K q z ∂ν ∂ν

def slots (K : Level → Level → ℝ) (L : List Level) (σ : Times) :=
  ∑ q ∈ L.toFinset, ∑ z ∈ L.toFinset, K (σ q) (σ z)

def boundedKernel (K : Level → Level → ℝ) :=
  Measurable (Function.uncurry K) ∧ ∃ B : ℝ, ∀ q z, K q z ∈ Icc 0 B

def assigned (L : List Level) (σ : Times) : Times := fun q => if q ∈ L then σ q else q

namespace Sample
variable {P : Parameters} (X : Sample P)

def initial (s : History.Word) (e : Bool) (x : ℝ) := jointTree (X.times s e x)

def pHit (s : History.Word) (e : Bool) (x : ℝ) (A : Labels) (U : PTree s) : Prop :=
  ∃ i ∈ A, U.sharedLevel (MarkedNames.mark i false) (MarkedNames.mark i true) ∈
    (X.initial s e x).forkNodes

def pTest (s : History.Word) (e : Bool) (x : ℝ) (A : Labels) (U : PTree s) :=
  if X.pHit s e x A U then
    scalarFactor X.Q X.D.profile.val (pair (none,false) (none,true)) A U *
      productMoment X.D X.ht.1 (X.test s x) A U
  else 0

def pRun (s : History.Word) (e : Bool) (x : ℝ) (A : Labels) :=
  (X.initial s e x).run (.ofFree X.D.s (freeMeasure X.D)) 0 (tags marks A) (X.pTest s e x A)

def pRoute (s : History.Word) (e : Bool) (x : ℝ) (A : Labels) (R : Route (PName s))
    (σ : Times) :=
  R.panel (.ofFree X.D.s (freeMeasure X.D)) (X.pTest s e x A) (assigned R.freeSlots σ)

def pPanel (s : History.Word) (e : Bool) (x : ℝ) (A : Labels) (l : PList s) :=
  CombPanel (none,false) (none,true) (X.mark s e x) 0 (jointPast (X.past s x)) l A

def oldLevel (s : History.Word) (e : Bool) (x : ℝ) : Index s → Level
  | none => X.mark s e x
  | some i => X.past s x i

def oldWidth (s : History.Word) : Index s → ℝ
  | none => X.width s
  | some i => X.widths s i

def cover (s : History.Word) (e : Bool) (x : ℝ) (q z : Level) :=
  Path.replicaMoment X.D q 1 2 +
    ∑ i : Index s, ∑ k : Index s, Spine.farEnvelope X.D X.ht.1 (X.oldWidth s i)
      (2*(s.length+1)) 2 (X.oldLevel s e x i) (X.oldLevel s e x k) q z

def pCost (s : History.Word) (e : Bool) (x : ℝ) :=
  X.r^2 + press (freeMeasure X.D) (X.cover s e x)

structure PFrame (s : History.Word) (e : Bool) (x : ℝ) (A : Labels) (U : PTree s)
    (F : Finset Level) : Prop where
  names : U.labels = (active (O := JointName s.length) A).val
  ordered : U.orderedForks
  subset : ∀ q ∈ U.forkNodes, q ∈ Set.range (X.oldLevel s e x) ∨ q ∈ F
  old : ∀ i : Fin s.length,
    ¬U.shareLeaf (.inl (some i,false)) (.inl (some i,true)) ∧
      U.sharedLevel (.inl (some i,false)) (.inl (some i,true)) = X.past s x i

def PCharge (s : History.Word) (e : Bool) (x : ℝ) (U : PTree s) (b : ℝ) : Prop :=
  ∃ u v : PName s, u ∈ U.labels ∧ v ∈ U.labels ∧ u ≠ v ∧ ¬U.shareLeaf u v ∧
    (b = Path.replicaMoment X.D (U.sharedLevel u v) 1 2 ∨
      ∃ (i : Index s) (a c : PName s), Spine.PairNames U a c u v ∧
        U.sharedLevel a c = X.oldLevel s e x i ∧
        b = Spine.weightedPair X.D X.ht.1 (X.oldWidth s i) (2*(s.length+1)) 2
          a c u v (X.oldLevel s e x i) U)

end Sample

def PrescribedGateStatement : Prop :=
  Inputs → ∀ P, Along P fun X => ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
    X.prescribed s e x = poolAverage (Finset.range 4) 3
      (fun A => (X.Q.alpha/2)^A.card * X.pRun s e x A) / (Nat.factorial 3 : ℝ)

def PrescribedRouteStatement : Prop :=
  Inputs → Uniform fun X C => ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
    ∀ A : Labels, A.card = 3 → ∃ l, X.pPanel s e x A l ∧
      let rs := routes 0 l (X.initial s e x)
      (rs.length : ℝ) ≤ Sides.price (depth s) C ∧
      (∀ R ∈ rs, R.freeSlots.length ≤ 6 ∧ R.freeSlots.Nodup ∧ Regular (X.pRoute s e x A R)) ∧
      X.pRun s e x A = (rs.map fun R => integrateSlots (freeMeasure X.D)
        (X.pRoute s e x A R) R.freeSlots id).sum

def PrescribedFrameStatement : Prop :=
  Inputs → Uniform fun X C => ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
    ∀ A : Labels, A.card = 3 → ∀ l, X.pPanel s e x A l →
    ∀ R ∈ routes 0 l (X.initial s e x), ∀ σ : Times,
      let U := R.tree.retimeClocks (assigned R.freeSlots σ)
      X.pRoute s e x A R σ = 0 ∨
        X.PFrame s e x A U (R.freeSlots.toFinset.image σ) ∧
        |X.pRoute s e x A R σ| ≤ Sides.price (depth s) C * |X.pTest s e x A U|

def PrescribedPowerStatement : Prop :=
  Inputs → Uniform fun X C => ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
    ∀ A : Labels, A.card = 3 → ∀ U F, X.PFrame s e x A U F →
      X.pTest s e x A U = 0 ∨ ∃ b, X.PCharge s e x U b ∧
        |X.pTest s e x A U| ≤ Sides.price (depth s) C * X.r * b

def PrescribedLocalStatement : Prop :=
  Inputs → Uniform fun X C => ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
    ∀ A : Labels, A.card = 3 → ∀ U F, X.PFrame s e x A U F →
    ∀ b, X.PCharge s e x U b → b ≤ Sides.price (depth s) C * X.r^2 ∨
      ∃ q ∈ F, ∃ z ∈ F, b ≤ X.cover s e x q z

def CoverRegularStatement : Prop :=
  ∀ (P : Parameters) (X : Sample P) (s : History.Word) (e : Bool),
    Measurable (fun t : ℝ × Level × Level => X.cover s e t.1 t.2.1 t.2.2) ∧
    ∃ B : ℝ, ∀ x q z, X.cover s e x q z ∈ Icc 0 B

def CoverTraceStatement : Prop :=
  Inputs → Uniform fun X C => ∀ s : History.Word, s.length ≤ X.d → ∀ e q z,
    Moving.Majorant X.χ (fun x => X.cover s e x q z)
      (Sides.price (depth s) C * (Path.replicaMoment X.D q 1 2 + X.r^4))

def CoverFubiniStatement : Prop :=
  Inputs → CoverRegularStatement → CoverTraceStatement →
    Uniform fun X C => ∀ s : History.Word, s.length ≤ X.d → ∀ e,
      Bill X.χ (X.pCost s e) (Sides.price (depth s) C * X.r^2)

def CoverSlotsStatement : Prop :=
  ∀ ν : Measure Level, IsFiniteMeasure ν → ν.real univ ≤ 1 →
    ∀ K : Level → Level → ℝ, boundedKernel K → ∀ L : List Level, L.Nodup → L.length ≤ 6 →
    ∀ σ : Times, Regular (slots K L) ∧
      integrateSlots ν (slots K L) L σ ≤ 36 * press ν K

def PrescribedPanelStatement : Prop :=
    Uniform fun X C => ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
      ∀ A : Labels, A.card = 3 → ∀ l, X.pPanel s e x A l →
      ∀ R ∈ routes 0 l (X.initial s e x), ∀ σ : Times,
        |X.pRoute s e x A R σ| ≤ Sides.price (depth s) C * X.r *
          (X.r^2 + slots (X.cover s e x) R.freeSlots σ)

def PrescribedPointStatement : Prop :=
  Inputs → PrescribedPowerStatement → PrescribedLocalStatement → PrescribedFrameStatement →
    CoverRegularStatement → PrescribedPanelStatement

def PrescribedBoundStatement : Prop :=
    Uniform fun X C => ∀ s : History.Word, s.length ≤ X.d → ∀ e x, x ∈ X.region →
      |X.prescribed s e x| ≤ Sides.price (depth s) C * X.r * X.pCost s e x

def PrescribedSumStatement : Prop :=
  Inputs → PrescribedGateStatement → PrescribedRouteStatement → PrescribedPanelStatement →
    CoverRegularStatement → CoverSlotsStatement → PrescribedBoundStatement

def PrescribedStatement : Prop := Uniform fun X C => X.Absolute X.prescribed C

end
end SKSharp.Low
