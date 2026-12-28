module
public import SX.Move.Statements.Decision
public import ShortMixedStampedLinear
public import ShortMixedCombRight
public import KPlacementRectangleWeight

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar

def moveStampStore (L : List ClockLevel) (σ τ : Times) : Times :=
  fun t => if t ∈ L then τ t else σ t

def MoveStampMaskStatement : Prop :=
  ∀ (ν : Measure ClockLevel) [IsFiniteMeasure ν] (L : List ClockLevel) (σ : Times),
    Measurable (moveStampStore L σ) ∧
    (∀ F : Times → ℝ, Regular F → integrateSlots ν F L σ =
      integrateSlots ν (fun τ => F (moveStampStore L σ τ)) L id) ∧
    ∀ P : Times → Prop, SlotsAE ν P L σ ↔
      SlotsAE ν (fun τ => P (moveStampStore L σ τ)) L id

def MoveStampTest {X : Type} (F : CompactTree X → ℝ) : Prop :=
  Admissible F ∧ ∀ S : CompactShape X,
    Continuous (fun p : CompactShape.clocks S => F (CompactShape.realize S p))

def MoveStampPointStatement : Prop :=
  ∀ (X I : Type) (l : Filter I) (w : CompactWeights), Continuous w.left →
    Continuous w.right → ∀ (R : Route X) (F : CompactTree X → ℝ), MoveStampTest F →
    ∀ (σ : I → Times) (q : Times), (∀ u, Tendsto (fun i => σ i u) l (𝓝 (q u))) →
    ∀ τ : Times, (∀ d ∈ R.draws, d.Separated (moveStampStore R.freeSlots q τ)) →
    Tendsto (fun i => R.panel w F (moveStampStore R.freeSlots (σ i) τ)) l
      (𝓝 (R.panel w F (moveStampStore R.freeSlots q τ)))

def MoveStampPanelStatement : Prop :=
  ∀ (X I : Type) (l : Filter I) [l.IsCountablyGenerated] (w : CompactWeights)
    [IsFiniteMeasure w.free], (∀ p, w.free {p} = 0) → Continuous w.left →
    Continuous w.right → ∀ R : Route X, (∀ d ∈ R.draws, d.Clean) →
    ∀ F : CompactTree X → ℝ, MoveStampTest F → Regular (R.panel w F) →
    ∀ (σ : I → Times) (q : Times), (∀ u, Tendsto (fun i => σ i u) l (𝓝 (q u))) →
    Tendsto (fun i => integrateSlots w.free (R.panel w F) R.freeSlots (σ i)) l
      (𝓝 (integrateSlots w.free (R.panel w F) R.freeSlots q))

def MoveStampRunStatement : Prop :=
  ∀ (D : Trial), (∀ p, freeMeasure D {p} = 0) →
    ∀ (X Y : Type) [TopologicalSpace Y] [FirstCountableTopology Y]
      (T : CompactTree X) (xs : List (X × ClockLevel)) (u : ClockLevel),
      Unused 0 T xs → ∀ (gs : List (ClockGate X)) (F : CompactTree X → ℝ),
      MoveStampTest F → ∀ σ : Y → Times, (∀ k, Continuous (fun y => σ y k)) →
      Continuous (fun y => stampedRun (.ofFree D.s (freeMeasure D)) 0 xs T (σ y) u gs F)

def MoveStampLinearStatement : Prop :=
  ∀ (D : Trial) (X B : Type) (T : CompactTree X) (xs : List (X × ClockLevel))
    (u : ClockLevel) (gs : List (ClockGate X)) (σ : Times)
    (F : (B → ℝ) → CompactTree X → ℝ), (∀ G, Admissible (F G)) → IsLinearMap ℝ F →
    IsLinearMap ℝ (fun G => stampedRun (.ofFree D.s (freeMeasure D)) 0 xs T σ u gs (F G))

def MoveStampFiniteStatement : Prop :=
  ∀ (Y B : Type) [TopologicalSpace Y] [Fintype B] (f : Y → (B → ℝ) → ℝ),
    (∀ y, IsLinearMap ℝ (f y)) → (∀ G, Continuous (fun y => f y G)) →
    Continuous (fun z : Y × (B → ℝ) => f z.1 z.2)

def MoveStampJointStatement : Prop :=
  ∀ (D : Trial), (∀ p, freeMeasure D {p} = 0) →
    ∀ (X Y B : Type) [TopologicalSpace Y] [FirstCountableTopology Y] [Fintype B]
      (T : CompactTree X) (xs : List (X × ClockLevel)) (u : ClockLevel),
      Unused 0 T xs → ∀ (gs : List (ClockGate X)) (F : (B → ℝ) → CompactTree X → ℝ),
      (∀ G, MoveStampTest (F G)) → IsLinearMap ℝ F →
      ∀ σ : Y → Times, (∀ k, Continuous (fun y => σ y k)) → ∀ c : ℝ,
      let f := fun z : Y × (B → ℝ) =>
        c * stampedRun (.ofFree D.s (freeMeasure D)) 0 xs T (σ z.1) u gs (F z.2)
      Continuous f ∧ ∀ y G (r : ℝ), f (y,r • G) = r * f (y,G)

structure MoveStampFrame (j : ℕ) (names : List (Name (JointName j))) where
  tree : CompactTree (Name (JointName j))
  slots : List (Name (JointName j) × ClockLevel)
  vertex : ClockLevel
  clocks : JointTimes j → Times
  fresh : slots.map Prod.fst = names
  unused : Unused 0 tree slots
  noTop : 1 ∉ slots.map Prod.snd
  point : vertex ∈ tree.forkNodes
  cont : ∀ k, Continuous (fun x => clocks x k)
  atZero : ∀ x, clocks x 0 = 0
  atTop : ∀ x, clocks x 1 = 1
  current : ∀ x, clocks x vertex = x.2
  chart : ∀ x, tree.retimeClocks (clocks x) = jointTree x
  unique : ∀ x, x.2 ∉ (jointPast x.1).map Prod.fst → x.2 ≠ 1 →
    ∀ q ∈ insert 1 tree.forkNodes, q ≠ vertex → clocks x q ≠ clocks x vertex

def MoveStampFrameStatement : Prop :=
  ∀ (j : ℕ) (names : List (Name (JointName j))), Nonempty (MoveStampFrame j names)

def MoveStampOrdinaryStatement : Prop :=
  ∀ (D : Trial), (∀ p, freeMeasure D {p} = 0) →
    ∀ (j : ℕ) (names : List (Name (JointName j))) (K : MoveStampFrame j names)
      (gs : List (ClockGate (Name (JointName j)))) (F : CompactTree (Name (JointName j)) → ℝ),
      Admissible F → ∀ x : JointTimes j,
      x.2 ∉ (jointPast x.1).map Prod.fst → x.2 ≠ 1 →
      let w := CompactWeights.ofFree D.s (freeMeasure D)
      stampedRun w 0 K.slots K.tree (K.clocks x) K.vertex gs F =
        (jointTree x).run w 0 names (fun U => clockGateProduct (hardClockGate x.2) gs U * F U)

def moveStampNames (O : Type) (second : Bool) : List (Name O) :=
  if second then marks 0 ++ marks 1 else marks 0

def moveStampGates (O : Type) (second : Bool) : List (ClockGate (Name O)) :=
  if second then mixedSplitGates 0 1 else [pairClockGate 0 false]

def moveStampScale (D : Trial) {n : ℕ} (Q : CompactRow n) (second : Bool) : ℝ :=
  Q.alpha / 2 * (if second then scalarSpeed D / 2 else 1)

def moveStampCharge (D : Trial) (ht : 0 < D.ρ) (hc : WeakClock D) {O : Type}
    (a b : O) (second : Bool) (G : (O → Configuration D.N) → ℝ)
    (U : CompactTree (Name O)) : ℝ :=
  let V := U.retimeClocks (varianceMap D)
  if second then scalarLinearDerivativeTest D hc ht G a b 0 1 (imageProfile D) V
  else scalarLinearTest D hc ht G a b 0 (imageProfile D) V

def MoveStampChargeStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (hc : WeakClock D) (O : Type) [Fintype O]
    (a b : O) (second : Bool) (G : (O → Configuration D.N) → ℝ),
    MoveStampTest (moveStampCharge D ht hc a b second G)

def MoveStampChargeLinearStatement : Prop :=
  ∀ (D : Trial) (ht : 0 < D.ρ) (hc : WeakClock D) (O : Type) (a b : O)
    (second : Bool), IsLinearMap ℝ (moveStampCharge D ht hc a b second)

def moveStampValue (D : Trial) (ht : 0 < D.ρ) {n : ℕ} (Q : CompactRow n)
    {O : Type} [Fintype O] (a b : O) (second : Bool) (T : CompactTree (Name O))
    (p : Level) (G : (O → Configuration D.N) → ℝ) : ℝ :=
  if second then Q.alpha / 2 * linearResponseSecond D ht Q G a b T 0 1 p
  else Q.alpha / 2 * linearResponseOff D ht Q G a b T 0 p

def MoveStampPhysicalStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D) (O : Type) [Fintype O]
      (a b : O), a ≠ b → ∀ (second : Bool) (T : CompactTree (Name O)),
      T.orderedForks → T.labels = (active ∅).val →
      ∀ (p : Level) (G : (O → Configuration D.N) → ℝ),
      let Q := CompactRow.ofTrial D hn ht hc
      moveStampScale D Q second *
        T.run (.ofFree D.s (freeMeasure D)) 0 (moveStampNames O second)
          (fun U => clockGateProduct (hardClockGate p) (moveStampGates O second) U *
            moveStampCharge D ht.1 hc a b second G U) =
        moveStampValue D ht.1 Q a b second T p G

def MoveStampSingleStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ (j : ℕ) (second : Bool), ∃ V : MoveTrace j D.N,
      Continuous V ∧ (∀ x G (r : ℝ), V (x,r • G) = r * V (x,G)) ∧
      ∀ x : JointTimes (j+1), (jointTree x).orderedForks →
        (jointTree x).labels = (active ∅).val →
        x.2 ∉ (jointPast x.1).map Prod.fst → x.2 ≠ 1 →
        ∀ G : JointTest (j+1) D.N,
          V (x,G) = moveStampValue D ht.1 (CompactRow.ofTrial D hn ht hc)
            (none,false) (none,true) second (jointTree x) x.2 G

def MoveStampsPartsStatement : Prop :=
  MoveStampMaskStatement ∧ MoveStampPointStatement ∧ MoveStampLinearStatement ∧
  MoveStampFiniteStatement ∧ MoveStampFrameStatement ∧ MoveStampChargeStatement ∧
  MoveStampChargeLinearStatement ∧ MoveStampPhysicalStatement

end
end SKSharp
