module
public import SX.Short.Statements.PrimitiveData

@[expose] public section
open MeasureTheory Set Filter SKUpper QuantitativePaper QuantitativeFollowup
open scoped Classical Topology

namespace SKSharp.Primitive
noncomputable section
open UpperFlank Heat Heat.Sites Heat.MarkedNames Heat.Placement Heat.Cubic Heat.Spine Cavity

variable {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (T : Template o) (d : Family o Z) (R : RouteOn o) (σ : Times)

abbrev away := {z | (z,σ) ∈ shiftAwaySet 0 T.pivotStamp T.tree R (T.lift ∘ d.x) d.t d.lo d.hi}

abbrev adjusted := Function.update (Function.update σ (0 : Level) 0) 1 1

structure Split where
  z₀ : Z
  valid : ShiftAt 0 T.pivotStamp T.tree (T.lift (d.x z₀)) (d.t z₀) (d.lo z₀) (d.hi z₀)
  ref : z₀ ∈ away T d R σ
  before : Spine (Names o)
  after : Spine (Names o)
  k : ℕ
  B : Fin k → Tree o
  frame : Frame R.tree T.pivotStamp T.tree (left o) (right o) (before.concat after) B
  clean : before.avoidsWindow ↑T.tree.forkNodes
  tail : stem after ⊆ ↑T.tree.forkNodes

variable {T d R σ} (u : Split T d R σ)
namespace Split
abbrev prefixSpine := u.before.retimeClocks (adjusted σ)
abbrev arm (i : Fin u.k) := (u.B i).retimeClocks (adjusted σ)
abbrev used := usedChildren u.arm (marksA o) (fun i => mark i false) (fun i => mark i true)
abbrev degree (i : Fin u.k) :=
  (armPairSet u.arm (marksA o) (fun i => mark i false) (fun i => mark i true) i).card
abbrev refTime := T.atTime (d.x u.z₀) σ T.pivotStamp
abbrev spine (z : Z) := u.prefixSpine.concat (u.after.retimeClocks (T.atTime (d.x z) σ))
abbrev changes := u.used.powerset.filter (fun K => 2 ≤ K.card)
abbrev physicalLawOn := d.χ.restrict (away T d R σ)
end Split

abbrev clipped (o : Order r) (R : RouteOn o) (σ : Times) (i : ℕ) (x y : Configuration r.D.N) :=
  SKUpper.clip o.b (sitePairPayoff r.D (R.tree.retimeClocks (adjusted σ)) i x y)

def charge (i : Fin u.k) :=
  o.b^(2*(u.degree i-1))*total o R σ

def OneArm : Prop :=
  ∀ i ∈ u.used, sideArmEnergy r.D (u.arm i)
    (armProduct r.D u.prefixSpine u.arm (marksA o) (fun j => mark j false) (fun j => mark j true)
      (clipped o R σ) i)
    (trialSideMass r.D u.prefixSpine) u.refTime ≤ charge u i

def change (K : Finset (Fin u.k)) (z : Z) :=
  let l := fun i => mark (O := JointName o.h) i false
  let g := fun i => mark (O := JointName o.h) i true
  forkIncrementSum r.D (u.spine z) u.arm
    (armProduct r.D (u.spine z) u.arm (marksA o) l g (clipped o R σ))
    (exteriorProduct r.D (u.spine z) u.arm (marksA o) l g (clipped o R σ) (d.G z ∘ old))
    u.used K (T.atTime (d.x z) σ T.pivotStamp) (d.t z)

abbrev rest (K : Finset (Fin u.k)) (i j : Fin u.k) :=
  let m := (exteriorPairSet u.arm (marksA o) (fun j => mark j false) (fun j => mark j true)).card
  o.C*o.b^m*remainingIncrementCap u.used K i j o.b u.degree*d.e*
    (Real.sqrt (charge u i)*Real.sqrt (charge u j))

def LocalChange : Prop :=
  ∀ᵐ z ∂d.χ.restrict (away T d R σ), T.physical d R (z,σ) = ∑ K ∈ u.changes, change u K z

def PairBudget : Prop :=
  ∀ K ∈ u.changes, ∀ i ∈ K, ∀ j ∈ K, i ≠ j →
    Moving.Majorant (d.χ.restrict (away T d R σ)) (fun z => |change u K z|) (rest u K i j)

def Charges : Prop :=
  u.changes.card ≤ 16 ∧ ∀ K ∈ u.changes, ∀ i ∈ K, ∀ j ∈ K, i ≠ j →
    rest u K i j ≤ 4*amount o*d.e*total o R σ

def Framework (T : Template o) (d : Family o Z) (R : RouteOn o) : Prop :=
  d.Strict ∧ T.motion d ∧ R ∈ T.activeRoutes ∧ namesOK o R

def EmptyOrSplit (T : Template o) (d : Family o Z) (R : RouteOn o) (σ : Times) : Prop :=
  d.χ (away T d R σ) = 0 ∨ Nonempty (Split T d R σ)

def FixedTree (T : Template o) (d : Family o Z) (R : RouteOn o) (σ : Times) : Prop :=
  let F := fun z => T.physical d R (z,σ)
  Integrable F d.χ ∧ listAbs d.χ F ≤ 64*amount o*d.e*total o R σ

def SplitStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (T : Template o) (d : Family o Z) (R : RouteOn o), Framework T d R →
    ∀ σ, EmptyOrSplit T d R σ

def OneArmStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    {T : Template o} {d : Family o Z} {R : RouteOn o}, Framework T d R →
    ∀ {σ} (u : Split T d R σ), OneArm u

def LocalChangeStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    {T : Template o} {d : Family o Z} {R : RouteOn o}, Framework T d R →
    ∀ {σ} (u : Split T d R σ), LocalChange u

def PairBudgetStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    {T : Template o} {d : Family o Z} {R : RouteOn o}, Framework T d R →
    ∀ {σ} (u : Split T d R σ), OneArm u → PairBudget u

def ChargesStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    {T : Template o} {d : Family o Z} {R : RouteOn o} {σ} (u : Split T d R σ), Charges u

def PhysicalSumStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (T : Template o) (d : Family o Z) (R : RouteOn o), Framework T d R →
    ∀ σ, EmptyOrSplit T d R σ →
      (∀ u : Split T d R σ, LocalChange u ∧ PairBudget u ∧ Charges u) → FixedTree T d R σ

def FixedTreeStatement : Prop :=
  ∀ {β : ℝ} {r : Row β} {o : Order r} {Z : Type} [MeasurableSpace Z]
    (T : Template o) (d : Family o Z) (R : RouteOn o), Framework T d R →
    ∀ σ, FixedTree T d R σ

end
end SKSharp.Primitive
