module
public import SX.Move.Statements.Link
public import SX.Move.Statements.Strict

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity

abbrev MoveRow (j N : ℕ) := JointTimes j × JointTest j N → Fin 8 → ℝ
abbrev MoveScalar (j N : ℕ) := JointTimes j × JointTest j N → ℝ

def MoveExtension (D : Trial) (ht : 0 < D.ρ) {n : ℕ} (Q : CompactRow n)
    (j k : ℕ) (pool : Labels) (R : MoveRow j D.N) : Prop :=
  ContinuousOn R (jointDomain D j (· ≤ ·) ×ˢ univ) ∧
    ∀ x ∈ jointDomain D j (· < ·), ∀ G, R (x,G) = jointTerms D ht Q pool k x G

def moveGate (D : Trial) (ht : 0 < D.ρ) {n : ℕ} (Q : CompactRow n)
    {j : ℕ} (x : JointTimes j) (G : JointTest j D.N) (S : Labels) : ℝ :=
  let i := combMark S
  let l := combMark (S.erase i)
  let f := combGateResponse D ht Q (none,false) (none,true) G (jointTree x) x.2 i l
  f false true + f true false

def movePairError (D : Trial) (ht : 0 < D.ρ) {n : ℕ} (Q : CompactRow n)
    {j : ℕ} (Z : MoveTrace j D.N) (x : JointTimes j) (G : JointTest j D.N) (S : Labels) : ℝ :=
  Q.alpha^2/8 * moveGate D ht Q x G S - blend D * moveBottom D Z (x,G)

def MoveFourErrors (D : Trial) (ht : 0 < D.ρ) {n : ℕ} (Q : CompactRow n)
    {j : ℕ} (Z : MoveTrace j D.N) (x : JointTimes j) (G : JointTest j D.N) (S : Labels) : Prop :=
  ∀ R : Finset (JointName j), (∀ f g, (∀ o ∈ R, f o = g o) → G f = G g) →
  let a : JointName j := (none,false)
  let b : JointName j := (none,true)
  let e := jointInclusion (JointName j)
  let B := jointPast x.1
  let V := fun q => combTree (.inl (e a)) (.inl (e b)) q (jointAugment B x.2)
  let i := combMark S
  let l := combMark (S.erase i)
  ∃ (K : RightFrame (Name (JointName j ⊕ Bool)) (marks i ++ marks l))
    (K' : RightFrame (Name (JointName j ⊕ Bool)) (marks l ++ marks i)),
    (∀ q, K.treeAt q = V q ∧ K'.treeAt q = V q) ∧
    movePairError D ht Q Z x G S =
      Q.alpha^2/8 * (jointMixedError D ht G a b B x.2 R i l K +
        jointMixedError D ht G a b B x.2 R l i K')

def MoveFourErrorsStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    let Q := CompactRow.ofTrial D hn ht hc
    ∀ (j : ℕ) (A Z : MoveTrace j D.N), MoveLinked D ht.1 hc Q j A Z →
    ∀ x ∈ jointDomain D j (· < ·), ∀ G, IgnoresMovingPair (D := D) G (none,false) (none,true) →
    ∀ S : Labels, S.card = 2 → MoveFourErrors D ht.1 Q Z x G S

def MovePoolAlgebraStatement : Prop :=
  ∀ (pool : Labels), 2 ≤ pool.card → ∀ (a b : ℝ) (f : Labels → ℝ),
    poolAverage pool 2 (fun S => a * f S - b) = a * poolAverage pool 2 f - b

def MoveAverageLinearStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (n : ℕ) (Q : CompactRow n) (j : ℕ)
    (x : JointTimes j), (jointTree x).orderedForks →
    ∀ (pool : Labels), 1 ≤ pool.card → ∀ G,
    combLinear D ht Q (none,false) (none,true) G (jointTree x) x.2 pool =
      jointOff D ht Q G (none,false) (none,true) (jointPast x.1) 0 x.2

def MoveExternal (D : Trial) {j : ℕ} (E : MoveScalar j D.N) : Prop :=
  ∀ (X : Type) [MeasurableSpace X] (χ : Measure X)
    (p : X → JointTimes j × JointTest j D.N), Measurable p →
    (∀ᵐ t ∂χ, (p t).1 ∈ jointDomain D j (· ≤ ·)) → AEStronglyMeasurable (E ∘ p) χ

def MoveExternalStatement : Prop :=
  ∀ (D : Trial) (j : ℕ) (E : MoveScalar j D.N),
    ContinuousOn E (jointDomain D j (· ≤ ·) ×ˢ univ) → MoveExternal D E

def MoveAccount (D : Trial) (ht : 0 < D.ρ) {n : ℕ} (Q : CompactRow n) {j : ℕ}
    (Z : MoveTrace j D.N) (pool : Labels) (R : MoveRow j D.N) (E : MoveScalar j D.N) : Prop :=
  ContinuousOn E (jointDomain D j (· ≤ ·) ×ˢ univ) ∧ MoveExternal D E ∧
  (∀ x ∈ jointDomain D j (· < ·), ∀ G, IgnoresMovingPair (D := D) G (none,false) (none,true) →
    E (x,G) = poolAverage pool 2 (movePairError D ht Q Z x G) ∧
    ∀ S ∈ pool.powersetCard 2, MoveFourErrors D ht Q Z x G S) ∧
  ∀ x ∈ jointDomain D j (· ≤ ·), ∀ G, IgnoresMovingPair (D := D) G (none,false) (none,true) →
    ∀ w : ℝ, 0 < w →
      R (x,G) 4 = blend D * w * Z (moveStage x x.2,w⁻¹ • moveChild D x G) + E (x,G)

def MoveAccountStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    let Q := CompactRow.ofTrial D hn ht hc
    ∀ (j k : ℕ) (pool : Labels), 2 ≤ pool.card →
    ∀ (A Z : MoveTrace j D.N), MoveLinked D ht.1 hc Q j A Z →
    ∀ R, MoveExtension D ht.1 Q j k pool R → ∃ E, MoveAccount D ht.1 Q Z pool R E

def MoveCenteredChargeStatement : Prop :=
  ∀ (D : Trial) (n : ℕ), 0 < n → D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1), WeakClock D → VarianceClockMassTransport D →
    ∀ (P : Type) [Fintype P] (G : (P → Configuration D.N) → ℝ) (c : ℝ) (i : ℕ)
      (T : CompactTree (Name P)), T.orderedForks → T.labels = (active {i}).val →
    observedCharge D ht.1 (fun z => G z - c) i T = observedCharge D ht.1 G i T

def MoveCenteredOffStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    let Q := CompactRow.ofTrial D hn ht hc
    ∀ (j : ℕ), ∀ x ∈ jointDomain D j (· < ·), ∀ (G : JointTest j D.N) (c : ℝ),
    let f := fun F => jointOff D ht.1 Q F (none,false) (none,true) (jointPast x.1) 0 x.2
    f (fun z => G z - c) = f G

def MoveLinearReadStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    let Q := CompactRow.ofTrial D hn ht hc
    ∀ (j k : ℕ) (pool : Labels), 1 ≤ pool.card →
    ∀ (A Z : MoveTrace j D.N), MoveStamped D ht.1 Q j A Z →
    ∀ R, MoveExtension D ht.1 Q (j+1) k pool R →
    ∀ x ∈ jointDomain D (j+1) (· ≤ ·), ∀ (G : JointTest (j+1) D.N) (c : ℝ),
      R (x,fun z => G z - c) 1 = A (x,G)

def MovePoolStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    let Q := CompactRow.ofTrial D hn ht hc
    ∀ j : ℕ, ∃ A Z, MoveLinked D ht.1 hc Q j A Z ∧
      ∀ (k : ℕ) (pool : Labels), 3 ≤ k → pool.card = k+1 →
        ∃ R R' E, MoveExtension D ht.1 Q j k pool R ∧
          MoveExtension D ht.1 Q (j+1) k pool R' ∧ MoveAccount D ht.1 Q Z pool R E ∧
          ∀ y ∈ jointDomain D (j+1) (· ≤ ·), ∀ (F : JointTest (j+1) D.N) (c : ℝ),
            R' (y,fun z => F z - c) 1 = A (y,F)

def MovePoolPartsStatement : Prop :=
  MoveExternalStatement ∧ MoveCenteredChargeStatement

end
end SKSharp
