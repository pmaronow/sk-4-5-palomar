module
public import SX.Move.Statements.Link
public import SpineTrim
public import ShortThermalWarpNames

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites

def movePromote {j : ℕ} : JointName j → JointName (j+1)
  | (none,b) => (some (Fin.last j),b)
  | (some i,b) => (some i.castSucc,b)

def moveSideNames (j : ℕ) : Finset (Name (JointName (j+1))) :=
  Finset.univ.image fun o : JointName j => Sum.inl (movePromote o)

def MoveCenterTrimStatement : Prop :=
  ∀ j : ℕ, Function.Injective (@movePromote j) ∧
    ∀ (x : JointTimes j) (v : Level),
      (jointTree (moveStage x v)).trimKeep (fun o => o ∈ moveSideNames j) =
        some ((jointTree x).rename (renameObserved movePromote))

def MoveCenterForwardStatement : Prop :=
  ∀ (j : ℕ) (x : JointTimes j) (v : Level),
    (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) → x.2 ≤ v →
      (jointTree (moveStage x v)).forward 0

def MoveCenterMarginalStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (j : ℕ) (x : JointTimes j) (v : Level),
    (List.ofFn x.1 ++ [x.2]).Pairwise (· ≤ ·) → x.2 ≤ v →
    ∀ F : JointTest j D.N,
      jointExpect D ht (jointTree (moveStage x v)) (fun z => F (z ∘ movePromote)) =
        jointExpect D ht (jointTree x) F

def moveCurrentProduct (D : Trial) {j : ℕ} (x : JointTimes j) (F : JointTest j D.N) :
    JointTest j D.N := fun z =>
  F z * centeredDrawOverlap D x.2 (z (none,false), z (none,true))

def MoveCenterLinearStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (j : ℕ) (x : JointTimes j) (F : JointTest j D.N) (c : ℝ),
    let Y := jointExpect D ht (jointTree x)
    let X := fun G => Y (timesOverlap G (none,false) (none,true))
    Y (c • moveCurrentProduct D x F) = c * (X F - expectedSelfOverlap D x.2 * Y F) ∧
    Y (fun z => F z - c) = Y F - c ∧
    X (fun z => F z - c) = X F - c * X (fun _ => 1)

def MoveCenterOldStatement : Prop :=
  ∀ (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1), 2 ≤ D.N → WeakClock D →
    VarianceClockMassTransport D → ∀ j : ℕ, ∀ x ∈ jointDomain D j (· ≤ ·),
    ∀ F : JointTest j D.N, IgnoresMovingPair (D := D) F (none,false) (none,true) →
    let T := jointTree x
    (∀ r : Level, (x.1,r) ∈ jointDomain D j (· ≤ ·) →
      jointExpect D ht.1 T F = jointExpect D ht.1 (jointTree (x.1,r)) F) ∧
    jointExpect D ht.1 T (timesOverlap (fun _ => 1) (none,false) (none,true)) =
      expectedSelfOverlap D x.2

def MoveCenterChildStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (j : ℕ), ∀ x ∈ jointDomain D j (· ≤ ·),
    ∀ G : JointTest j D.N, IgnoresMovingPair (D := D) G (none,false) (none,true) →
    ∀ v ∈ Ico x.2 (1 : Level), ∀ c : ℝ,
    let T := jointTree x
    let J := c • moveChild D x G
    IgnoresMovingPair (D := D) J (none,false) (none,true) ∧
    jointExpect D ht (jointTree (moveStage x v)) J =
      c * (jointExpect D ht T (timesOverlap G (none,false) (none,true)) -
        expectedSelfOverlap D x.2 * jointExpect D ht T G)

def MoveCenterNormalizedStatement : Prop :=
  ∀ (D : Trial) (ht : D.ρ ∈ Ioo (0:ℝ) 1), 2 ≤ D.N → WeakClock D →
    VarianceClockMassTransport D → ∀ j : ℕ, ∀ x ∈ jointDomain D j (· ≤ ·),
    ∀ F : JointTest j D.N, IgnoresMovingPair (D := D) F (none,false) (none,true) →
    let T := jointTree x
    let Y := jointExpect D ht.1 T F
    let G := fun z => F z - Y
    IgnoresMovingPair (D := D) G (none,false) (none,true) ∧ jointExpect D ht.1 T G = 0 ∧
    ∀ (w : ℝ), 0 < w → ∀ v ∈ Ico x.2 (1 : Level),
      let J := w⁻¹ • moveChild D x G
      IgnoresMovingPair (D := D) J (none,false) (none,true) ∧
      (∀ z, J z = (moveChild D x F z - Y * centeredDrawOverlap D x.2
        (z (some (Fin.last j),false), z (some (Fin.last j),true))) / w) ∧
      jointExpect D ht.1 (jointTree (moveStage x v)) J =
        (jointExpect D ht.1 T (timesOverlap F (none,false) (none,true)) -
          expectedSelfOverlap D x.2 * Y) / w

def MoveCenterStatement : Prop :=
  MoveCenterOldStatement ∧ MoveCenterChildStatement ∧ MoveCenterNormalizedStatement

def MoveCenterPartsStatement : Prop :=
  MoveCenterTrimStatement ∧ MoveCenterForwardStatement ∧ MoveCenterLinearStatement

end
end SKSharp
