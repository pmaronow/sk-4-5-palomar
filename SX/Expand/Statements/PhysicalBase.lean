module
public import SX.Expand.Interface
public import ReplicaMean

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Thermal

def ExpPhysLabelsStatement : Prop :=
  ∀ (j : ℕ) (x : JointTimes j),
    (jointTree x).labels = (emptyNames (JointName j)).val

def ExpPhysNamedMarginalStatement : Prop :=
  ∀ (D : Trial) (m : ℕ), 0 < m → D.N = m+1 →
    ∀ ht : D.ρ ∈ Ioo (0:ℝ) 1, WeakClock D → (∀ q, freeMeasure D {q} = 0) →
    ∀ (X : Type) (T : CompactTree X), T.orderedForks → T.labels.Nodup →
    ∀ x y : X, x ≠ y → x ∈ T.labels → y ∈ T.labels → ¬T.shareLeaf x y →
    ∀ F : Path.PairSpin D → ℝ,
    T.namedEval (trialCompleted D ht.1) D.profile.val D.s (fun w => F (w x,w y)) =
      ∫ z, F z.2 ∂replicaLaw D (T.sharedLevel x y)

def ExpPhysPairStatement : Prop :=
  ∀ (D : Trial) (m : ℕ), 0 < m → D.N = m+1 →
    ∀ ht : D.ρ ∈ Ioo (0:ℝ) 1, WeakClock D → (∀ q, freeMeasure D {q} = 0) →
    ∀ (X : Type) (T : CompactTree X), T.orderedForks → T.labels.Nodup →
    ∀ x y : X, x ≠ y → x ∈ T.labels → y ∈ T.labels → ¬T.shareLeaf x y →
    T.namedEval (trialCompleted D ht.1) D.profile.val D.s (fun w => overlap D.N (w x) (w y)) =
      expectedSelfOverlap D (T.sharedLevel x y)

def ExpPhysBaseStatement : Prop :=
  ExpPhysLabelsStatement ∧ ExpPhysPairStatement ∧ MeanSeedStatement

end
end SKSharp
