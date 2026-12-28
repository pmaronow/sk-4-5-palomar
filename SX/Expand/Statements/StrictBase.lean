module
public import SX.Expand.Statements.PhysicalBase
public import SX.Expand.Statements.Chart
public import ShortThermalActiveSymmetry

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.CompactRow Scalar Cavity Thermal

structure ExpStrictChart (D : Trial) {j : ℕ} (x : JointTimes j) : Prop where
  before : Before 0 (jointTree x)
  ordered : (jointTree x).orderedForks
  live : (jointTree x).occupied
  names : (jointTree x).labels = (emptyNames (JointName j)).val
  supported : ∀ q ∈ (jointTree x).forkNodes, q ∈ freeSupport D
  interior : x.2 ∈ Ioo (0:Level) 1
  separate : ¬(jointTree x).shareLeaf (.inl (none,false)) (.inl (none,true))
  level : (jointTree x).sharedLevel (.inl (none,false)) (.inl (none,true)) = x.2

def expStrictShapeStatement : Prop :=
  ∀ (D : Trial) (j : ℕ), ∀ x ∈ jointDomain D j (· < ·),
    StrictAt 0 (jointTree x) ∧ (jointTree x).occupied

def expStrictChartStatement : Prop :=
  ∀ (D : Trial) (j : ℕ), ∀ x ∈ jointDomain D j (· < ·), ExpStrictChart D x

def expStrictSpine (D : Trial) {j : ℕ} (x : JointTimes j) : Spine (Name (JointName j)) :=
  comb (jointPast (varianceMap D ∘ x.1))

def expStrictWindowStatement : Prop :=
  ∀ D : Trial, WeakClock D → ∀ (j : ℕ), ∀ x ∈ jointDomain D j (· < ·),
    ∃ l : Level, varianceMap D x.2 ∈ Ioo l 1 ∧ (expStrictSpine D x).avoidsWindow (Ioo l 1)

def expStrictFrameStatement : Prop :=
  ∀ D : Trial, WeakClock D → ∀ (j : ℕ), ∀ x ∈ jointDomain D j (· < ·),
    ExpStrictChart D x →
    let S := expStrictSpine D x
    let q := varianceMap D x.2
    let V := (jointTree x).retimeClocks (varianceMap D)
    V = S.pairChart (.inl (none,false)) (.inl (none,true)) q ∧
    V.orderedForks ∧ V.Reduced ∧ V.labels = (emptyNames (JointName j)).val ∧
    S.excludesClock q ∧ ∃ l : Level, q ∈ Ioo l 1 ∧ V.windowForks (Ioo l 1) = q ::ₘ 0

def expStrictAffineStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (X : Type) (T : CompactTree X)
    (B G : (X → Configuration D.N) → ℝ) (b c : ℝ),
    let E := T.namedEval (trialCompleted D ht) D.profile.val D.s
    E B = b →
    E (fun _ => 1) = 1 ∧
    E (fun z => G z - c) = E G - c ∧
    E (fun z => (G z - c) * B z) = E (fun z => G z * B z) - b * c ∧
    E (fun z => (B z - b) * G z) = E (fun z => G z * B z) - b * E G ∧
    E (fun z => (B z - b) * 1) = 0 ∧
    E (fun z => (B z - b) * (G z - c)) = E (fun z => (B z - b) * G z)

def expStrictCurrentStatement : Prop :=
  ∀ (D : Trial) (m : ℕ), 0 < m → D.N = m+1 →
    ∀ ht : D.ρ ∈ Ioo (0:ℝ) 1, WeakClock D → (∀ q, freeMeasure D {q} = 0) →
    ∀ (j : ℕ) (x : JointTimes j), ExpStrictChart D x →
    jointExpect D ht.1 (jointTree x)
      (fun w => overlap D.N (w (none,false)) (w (none,true))) = expectedSelfOverlap D x.2

def expStrictSwapStatement : Prop :=
  ∀ (D : Trial) (hc : WeakClock D) (ht : 0 < D.ρ) (j : ℕ) (x : JointTimes j),
    ExpStrictChart D x →
    ∀ (G : JointTest j D.N), IgnoresMovingPair (D := D) G (none,false) (none,true) →
    ∀ i : ℕ,
    scalarClockResponse D hc ht G i
      ((expStrictSpine D x).pairChart (mark i false) (mark i true) (varianceMap D x.2)) =
      jointExpect D ht (jointTree x) (fun z =>
        (overlap D.N (z (none,false)) (z (none,true)) - expectedSelfOverlap D x.2) * G z)

end
end SKSharp
