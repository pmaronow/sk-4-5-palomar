module
public import SX.Move.Interface

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar

def moveRename {P : Type} (π : Equiv.Perm ℕ) : Name P → Name P :=
  Sum.map id (Prod.map π id)

def MoveRunNamesStatement : Prop :=
  ∀ (P : Type) [Fintype P] (T : CompactTree (Name P)),
    T.orderedForks → T.labels = (active ∅).val →
    ∀ (π : Equiv.Perm ℕ) (w : CompactWeights) (i : ℕ)
      (F H : CompactTree (Name P) → ℝ),
      ((∀ U, U.orderedForks → U.labels = (active {i}).val → F U = H (U.rename (moveRename π))) →
        T.run w 0 (marks i) F = T.run w 0 (marks (π i)) H) ∧
      (∀ l, i ≠ l →
        (∀ U, U.orderedForks → U.labels = (active {i,l}).val → F U = H (U.rename (moveRename π))) →
        T.run w 0 (marks i ++ marks l) F = T.run w 0 (marks (π i) ++ marks (π l)) H)

def MovePhysicalNamesStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (P : Type) (G : (P → Configuration D.N) → ℝ)
    (π : Equiv.Perm ℕ) (U : CompactTree (Name P)), U.labels.Nodup →
    ∀ i : ℕ,
      observedCharge D ht G i U = observedCharge D ht G (π i) (U.rename (moveRename π)) ∧
      ∀ (v : Level) (s : Bool),
        clockGateFactor (hardClockGate v) (pairClockGate i s) U =
        clockGateFactor (hardClockGate v) (pairClockGate (π i) s) (U.rename (moveRename π))

def MoveScalarNamesStatement : Prop :=
  ∀ (D : Trial) (m : ℕ) (Q : CompactRow m) (P : Type) [Fintype P] (a b : P), a ≠ b →
    ∀ (π : Equiv.Perm ℕ) (U : CompactTree (Name P)), U.orderedForks →
    ∀ i : ℕ,
      (U.labels = (active {i}).val →
        scalarFactor Q D.profile.val (pair a b) {i} U =
          scalarFactor Q D.profile.val (pair a b) {π i} (U.rename (moveRename π))) ∧
      (∀ l : ℕ, i ≠ l → U.labels = (active {i,l}).val →
        scalarFactor Q D.profile.val (pair a b) {i,l} U =
          scalarFactor Q D.profile.val (pair a b) {π i,π l} (U.rename (moveRename π)))

def MoveLabelsStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (m : ℕ) (Q : CompactRow m) (P : Type) [Fintype P]
    (G : (P → Configuration D.N) → ℝ) (a b : P), a ≠ b →
    ∀ (B : Observations (Name P)) (v : Level),
    let T := combTree (.inl a) (.inl b) v B
    T.orderedForks → T.labels = (active ∅).val →
      (∀ i, jointOff D ht Q G a b B i v = jointOff D ht Q G a b B 0 v) ∧
      (∀ i l, i ≠ l →
        jointSecond D ht Q G a b B i l v = jointSecond D ht Q G a b B 0 1 v)

def MovePhysicalChartStatement : Prop :=
  ∀ (P : Type) [Fintype P] (a b : P) (B : Observations (Name P)) (t q : Level),
    (∀ z ∈ B.map Prod.fst, z ≤ t) → t < q →
    let T := fun v => combTree (.inl a) (.inl b) v B
    StrictAt 0 (T q) → (T q).labels = (active ∅).val →
    ∀ v, t < v → StrictAt 0 (T v) ∧ (T v).labels = (active ∅).val

def MoveScalarChartStatement : Prop :=
  ∀ (D : Trial) (hc : WeakClock D) (P : Type) [Fintype P]
    (a b : P) (B : Observations (Name P)) (t : Level),
    (∀ z ∈ B.map Prod.fst, z ≤ t) →
    let T := fun v => combTree (.inl a) (.inl b) v B
    (∀ v, t < v → StrictAt 0 (T v) ∧ (T v).labels = (active ∅).val) →
    ∃ S : Spine (Name P),
      S.avoidsWindow (Ioo (varianceMap D t) 1) ∧
      (∀ z ∈ Ioo (varianceMap D t) 1,
        let V := S.pairChart (.inl a) (.inl b) z
        V.orderedForks ∧ Before 0 V ∧ V.Reduced ∧ V.labels = (active ∅).val) ∧
      ∀ z, physicalPairChart D hc S a b z = T ((trialClockEquiv D hc).symm z)

def MoveOffBottomStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ (P : Type) [Fintype P] (G : (P → Configuration D.N) → ℝ) (a b : P), a ≠ b →
    IgnoresMovingPair (D := D) G a b →
    ∀ (S : Spine (Name P)) (t : Level),
    let p := varianceMap D t
    p < 1 → S.avoidsWindow (Ioo p 1) →
    (∀ z ∈ Ioo p 1,
      let V := S.pairChart (.inl a) (.inl b) z
      V.orderedForks ∧ Before 0 V ∧ V.Reduced ∧ V.labels = (active ∅).val) →
    ∀ i : ℕ,
    let Q := CompactRow.ofTrial D hn ht hc
    Tendsto (fun v => linearResponseOff D ht.1 Q G a b
        (physicalPairChart D hc S a b (varianceMap D v)) i v)
      (𝓝[>] t) (𝓝 (scalarLinearRightExtension D hc ht.1 G a b i (imageProfile D) S p))

def MoveDerivativeIntegralStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ (P : Type) [Fintype P] (G : (P → Configuration D.N) → ℝ) (a b : P), a ≠ b →
    ∀ (S : Spine (Name P)) (p q : Level), p < q → q < 1 → S.avoidsWindow (Ioo p 1) →
    (∀ z ∈ Ioc p q,
      let V := S.pairChart (.inl a) (.inl b) z
      V.orderedForks ∧ Before 0 V ∧ V.Reduced ∧ V.labels = (active ∅).val) →
    ∀ i l : ℕ, i ≠ l →
    let Q := CompactRow.ofTrial D hn ht hc
    let ψ := (trialClockEquiv D hc).symm
    IntervalIntegrable (fun s => linearResponseSecond D ht.1 Q G a b
      (physicalPairChart D hc S a b (kernelLevel s)) i l (ψ (kernelLevel s)))
      volume (p : ℝ) (q : ℝ)

def MoveSecondBottomStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ (P : Type) [Fintype P] (G : (P → Configuration D.N) → ℝ) (a b : P), a ≠ b →
    ∀ (B : Observations (Name P)) (t : Level), t < 1 →
    let T := fun v => combTree (.inl a) (.inl b) v B
    (∀ v, t < v → StrictAt 0 (T v) ∧ (T v).labels = (active ∅).val) →
    let Q := CompactRow.ofTrial D hn ht hc
    ∃ Z, Tendsto (jointSecond D ht.1 Q G a b B 0 1) (𝓝[>] t) (𝓝 Z)

def MoveStrictPartsStatement : Prop :=
  MoveRunNamesStatement ∧ MovePhysicalNamesStatement ∧ MoveScalarNamesStatement ∧
  MovePhysicalChartStatement ∧ MoveScalarChartStatement ∧ MoveOffBottomStatement ∧
  MoveDerivativeIntegralStatement ∧ MoveSecondBottomStatement

end
end SKSharp
