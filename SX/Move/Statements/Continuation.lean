module
public import SX.Move.Statements.Decision

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity

def moveStage {j : ℕ} (x : JointTimes j) (v : Level) : JointTimes (j+1) :=
  (Fin.snoc x.1 x.2, v)

def MoveStageStatement : Prop :=
  ∀ j : ℕ, Continuous (fun z : JointTimes j × Level => moveStage z.1 z.2) ∧
    (∀ x : JointTimes j, ∀ v, (moveStage x v).1 (Fin.last j) = x.2) ∧
    ∀ (D : Trial) (rel : Level → Level → Prop),
      ∀ y ∈ jointContinuation D j rel,
        ∃ x ∈ jointDomain D j rel, y = moveStage x y.2 ∧ x.2 ≤ y.2 ∧ y.2 < 1

def MoveNamesStatement : Prop :=
  ∀ j : ℕ, ∀ x : JointTimes j, (jointTree x).labels = (active ∅).val

def MoveStrictTreeStatement : Prop :=
  ∀ (D : Trial) (j : ℕ), ∀ x ∈ jointDomain D j (· < ·),
    StrictAt 0 (jointTree x) ∧ x.2 < 1 ∧
    x.2 ∈ (jointPast (moveStage x x.2).1).map Prod.fst ∧
    (∀ z ∈ (jointPast (moveStage x x.2).1).map Prod.fst, z ≤ x.2) ∧
    ∀ v : Level, x.2 < v →
      StrictAt 0 (jointTree (moveStage x v)) ∧
      v ∉ (jointPast (moveStage x v).1).map Prod.fst

def moveCurve (D : Trial) (hc : WeakClock D) {j : ℕ} (Z : MoveTrace j D.N)
    (x : JointTimes j) (G : JointTest (j+1) D.N) (s : ℝ) : ℝ :=
  Z (moveStage x ((trialClockEquiv D hc).symm (kernelLevel s)), G)

def MoveInterval (D : Trial) (hc : WeakClock D) {j : ℕ} (A Z : MoveTrace j D.N)
    (x : JointTimes j) (v : Level) (G : JointTest (j+1) D.N) : Prop :=
  let r := (varianceMap D x.2 : ℝ)
  let s := (varianceMap D v : ℝ)
  let f := moveCurve D hc Z x G
  IntervalIntegrable f volume r s ∧
    (∫ u in r..s, f u) = A (moveStage x v,G) - A (moveStage x x.2,G)

def MoveIntervalLaw (D : Trial) (hc : WeakClock D) {j : ℕ} (A Z : MoveTrace j D.N)
    (rel : Level → Level → Prop) : Prop :=
  ∀ x ∈ jointDomain D j rel, ∀ v, x.2 ≤ v → v < 1 →
    ∀ G, IgnoresMovingPair (D := D) G (none,false) (none,true) → MoveInterval D hc A Z x v G

def MovePassStatement : Prop :=
  ∀ (D : Trial) (hc : WeakClock D) (j : ℕ) (A Z : MoveTrace j D.N),
    Continuous (fun z : JointTimes j × Level => moveStage z.1 z.2) →
    jointDomain D j (· ≤ ·) ⊆ closure (jointDomain D j (· < ·)) →
    Continuous A → Continuous Z →
    MoveIntervalLaw D hc A Z (· < ·) → MoveIntervalLaw D hc A Z (· ≤ ·)

def MoveOpenCurveStatement : Prop :=
  ∀ (D : Trial) (hc : WeakClock D) (t v : Level), t < v →
    ∀ u ∈ Ioo (varianceMap D t : ℝ) (varianceMap D v : ℝ),
      (trialClockEquiv D hc).symm (kernelLevel u) ∈ Ioo t v

def MoveInteriorStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ (j : ℕ) (A Z : MoveTrace j D.N),
      MoveStamped D ht.1 (CompactRow.ofTrial D hn ht hc) j A Z →
      MoveIntervalLaw D hc A Z (· < ·)

def MoveDenseStatement : Prop :=
  ∀ (D : Trial) (n : ℕ), 0 < n → D.N = n+1 →
    D.ρ ∈ Ioo (0:ℝ) 1 → WeakClock D → VarianceClockMassTransport D →
    ∀ j, jointDomain D j (· ≤ ·) ⊆ closure (jointDomain D j (· < ·))

def MovePathStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ j : ℕ, ∃ A Z, MoveStamped D ht.1 (CompactRow.ofTrial D hn ht hc) j A Z ∧
      MoveIntervalLaw D hc A Z (· ≤ ·)

def MoveSecant (D : Trial) (hc : WeakClock D) {j : ℕ} (A Z : MoveTrace j D.N) : Prop :=
  ∀ x ∈ jointDomain D j (· ≤ ·), ∀ p q : Level, x.2 ≤ p → p < q → q < 1 →
    ∀ G, IgnoresMovingPair (D := D) G (none,false) (none,true) →
    let r := (varianceMap D p : ℝ)
    let s := (varianceMap D q : ℝ)
    let z := Z (moveStage x x.2,G)
    let f := fun y => moveCurve D hc Z x G y - z
    0 < s-r ∧ IntervalIntegrable f volume r s ∧
      A (moveStage x q,G) - A (moveStage x p,G) - (s-r)*z = ∫ y in r..s, f y

def MoveSecantStatement : Prop :=
  ∀ (D : Trial) (hc : WeakClock D) (j : ℕ) (A Z : MoveTrace j D.N),
    MoveIntervalLaw D hc A Z (· ≤ ·) → MoveSecant D hc A Z

def MoveGeometryPartsStatement : Prop :=
  MoveStageStatement ∧ MoveNamesStatement ∧ MoveStrictTreeStatement ∧
    MovePassStatement ∧ MoveOpenCurveStatement

end
end SKSharp
