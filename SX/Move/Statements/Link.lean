module
public import SX.Move.Statements.Continuation
public import SX.Move.Statements.Orders

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity

def moveSend {j : ℕ} : JointName j ⊕ Bool → JointName (j+1)
  | .inl (k,b) => (k.map Fin.castSucc,b)
  | .inr b => (some (Fin.last j),b)

def moveInjected (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N) :
    ((JointName j ⊕ Bool) → Configuration D.N) → ℝ :=
  augmentedMixedTest D (fun w => G (w ∘ jointInclusion (JointName j))) x.2 (.inr false) (.inr true)

def moveChild (D : Trial) {j : ℕ} (x : JointTimes j) (G : JointTest j D.N) :
    JointTest (j+1) D.N := fun w => moveInjected D x G (w ∘ moveSend)

def moveBottom (D : Trial) {j : ℕ} (Z : MoveTrace j D.N)
    (z : JointTimes j × JointTest j D.N) : ℝ :=
  Z (moveStage z.1 z.1.2,moveChild D z.1 z.2)

def moveAugSlope (D : Trial) (ht : 0 < D.ρ) {n : ℕ} (Q : CompactRow n)
    {j : ℕ} (x : JointTimes j) (G : JointTest j D.N) : ℝ :=
  let e := jointInclusion (JointName j)
  jointSlope D ht Q (moveInjected D x G) (e (none,false)) (e (none,true))
    (jointAugment (jointPast x.1) x.2) x.2

def MoveSendStatement : Prop :=
  ∀ j : ℕ, Function.Bijective (@moveSend j) ∧
    ∀ (x : JointTimes j) (v : Level),
      renameObservations (renameObserved moveSend) (jointAugment (jointPast x.1) x.2) =
        jointPast (moveStage x v).1

def MoveChildContinuousStatement : Prop :=
  ∀ (D : Trial) (j : ℕ),
    Continuous (fun z : JointTimes j × JointTest j D.N => moveChild D z.1 z.2)

def MoveChildIgnoreStatement : Prop :=
  ∀ (D : Trial) (j : ℕ) (x : JointTimes j) (G : JointTest j D.N),
    IgnoresMovingPair (D := D) G (none,false) (none,true) →
    ∀ c : ℝ, IgnoresMovingPair (D := D) (c • moveChild D x G) (none,false) (none,true)

def MoveOldRenameStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D),
    ∀ (P R : Type) [Fintype P] [Fintype R] (e : P → R), Function.Bijective e →
    ∀ (G : (P → Configuration D.N) → ℝ) (a b : P), a ≠ b →
    ∀ (B : Observations (Name P)) (v : Level),
    let E := renameObservations (renameObserved e) B
    let T := combTree (.inl a) (.inl b) v B
    let V := combTree (.inl (e a)) (.inl (e b)) v E
    T.orderedForks → T.labels = (active ∅).val →
    V.orderedForks → V.labels = (active ∅).val →
    let Q := CompactRow.ofTrial D hn ht hc
    jointSecond D ht.1 Q G a b B 0 1 v =
      jointSecond D ht.1 Q (fun w => G (w ∘ e)) (e a) (e b) E 0 1 v

def MoveAlignStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D),
    let Q := CompactRow.ofTrial D hn ht hc
    ∀ (j : ℕ) (A Z : MoveTrace j D.N), MoveStamped D ht.1 Q j A Z →
      ∀ x ∈ jointDomain D j (· < ·), ∀ G : JointTest j D.N,
        moveBottom D Z (x,G) = moveAugSlope D ht.1 Q x G

def MoveBottomContinuousStatement : Prop :=
  ∀ (D : Trial) (j : ℕ) (Z : MoveTrace j D.N), Continuous Z → Continuous (moveBottom D Z)

def MoveLinked (D : Trial) (ht : 0 < D.ρ) (hc : WeakClock D) {n : ℕ}
    (Q : CompactRow n) (j : ℕ) (A Z : MoveTrace j D.N) : Prop :=
  MoveStamped D ht Q j A Z ∧ MoveIntervalLaw D hc A Z (· ≤ ·) ∧
  MoveSecant D hc A Z ∧ Continuous (moveBottom D Z) ∧
  (∀ x ∈ jointDomain D j (· < ·), ∀ G, moveBottom D Z (x,G) = moveAugSlope D ht Q x G) ∧
  ∀ x ∈ jointDomain D j (· ≤ ·), ∀ (G : JointTest j D.N),
    IgnoresMovingPair (D := D) G (none,false) (none,true) →
    ∀ w : ℝ, 0 < w →
      let F := w⁻¹ • moveChild D x G
      IgnoresMovingPair (D := D) F (none,false) (none,true) ∧
      moveBottom D Z (x,G) = w * Z (moveStage x x.2,F) ∧
      ∀ v : Level, x.2 ≤ v → v < 1 → MoveInterval D hc A Z x v F

def MoveLinkedStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ j : ℕ, ∃ A Z, MoveLinked D ht.1 hc (CompactRow.ofTrial D hn ht hc) j A Z

def MoveLinkPartsStatement : Prop :=
  MoveSendStatement ∧ MoveChildContinuousStatement ∧ MoveOldRenameStatement

end
end SKSharp
