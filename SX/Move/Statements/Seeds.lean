module
public import SX.Move.Statements.Pool
public import SX.Move.Statements.Center

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity UpperFlank

def moveClipOrder : JointName 1 → Fin 4
  | (some _,false) => 0
  | (some _,true) => 1
  | (none,false) => 2
  | (none,true) => 3

def moveMeanTimes (q : Level) : JointTimes 0 := (fun _ => q,q)
def moveClipTimes (p q : Level) : JointTimes 1 := (fun _ => q,p)
def moveClip (D : Trial) (H : ℝ) (q : Level) : JointTest 1 D.N :=
  fun z => centeredPairClipAt D H q (z (some 0,false)) (z (some 0,true))

def MoveClipTransportStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (p q : Level), q ≤ p →
    ∀ (F : JointTest 1 D.N),
      jointExpect D ht (jointTree (moveClipTimes p q)) F =
        jointExpect D ht (jointClipTree p q) (fun z => F (z ∘ moveClipOrder))

def MoveSeedAt (D : Trial) (ht : 0 < D.ρ) (hc : WeakClock D) {n j : ℕ} (Q : CompactRow n)
    (x : JointTimes j) (G : JointTest j D.N) (Y : ℝ) : Prop :=
  x ∈ jointDomain D j (· ≤ ·) ∧ IgnoresMovingPair (D := D) G (none,false) (none,true) ∧
  ∃ A Z, MoveLinked D ht hc Q j A Z ∧
  ∀ (k : ℕ) (pool : Labels), 3 ≤ k → pool.card = k+1 →
    ∃ R R' E, MoveExtension D ht Q j k pool R ∧ MoveExtension D ht Q (j+1) k pool R' ∧
      MoveAccount D ht Q Z pool R E ∧
      ∀ w : ℝ, 0 < w →
        let F := w⁻¹ • moveChild D x G
        R (x,G) 4 = blend D * w * Z (moveStage x x.2,F) + E (x,G) ∧
        (∀ v ∈ Ico x.2 (1 : Level),
          jointExpect D ht (jointTree (moveStage x v)) F = Y / w ∧
          (moveStage x v ∈ jointDomain D (j+1) (· ≤ ·) →
            R' (moveStage x v,fun z => F z - Y / w) 1 = A (moveStage x v,F))) ∧
        ∀ l r : Level, x.2 ≤ l → l < r → r < 1 →
          MoveInterval D hc A Z x l F ∧ MoveInterval D hc A Z x r F

def MoveSeedEvalStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ j : ℕ, ∀ x ∈ jointDomain D j (· ≤ ·), ∀ G : JointTest j D.N,
    IgnoresMovingPair (D := D) G (none,false) (none,true) →
    let T := jointTree x
    MoveSeedAt D ht.1 hc (CompactRow.ofTrial D hn ht hc) x G
      (jointExpect D ht.1 T (timesOverlap G (none,false) (none,true)) -
        expectedSelfOverlap D x.2 * jointExpect D ht.1 T G)

def MoveSeedStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    let Q := CompactRow.ofTrial D hn ht hc
    ∀ q ∈ Ioo (0:Level) 1 ∩ freeSupport D,
      MoveSeedAt D ht.1 hc Q (moveMeanTimes q) (fun _ => 1) 0 ∧
      ∀ H : ℝ, 0 < H → ∀ p ∈ Ioo (0:Level) 1 ∩ freeSupport D, q ≤ p →
        jointExpect D ht.1 (jointTree (moveClipTimes p q)) (moveClip D H q) = 0 ∧
        MoveSeedAt D ht.1 hc Q (moveClipTimes p q) (moveClip D H q) (clippedCovarianceAt D H p q)

end
end SKSharp
