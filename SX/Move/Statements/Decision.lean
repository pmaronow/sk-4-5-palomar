module
public import SX.Move.Interface

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity

abbrev MoveTrace (j N : ℕ) := JointTimes (j+1) × JointTest (j+1) N → ℝ

def MoveStamped (D : Trial) (ht : 0 < D.ρ) {n : ℕ} (Q : CompactRow n)
    (j : ℕ) (A Z : MoveTrace j D.N) : Prop :=
  Continuous A ∧ Continuous Z ∧
  (∀ x G (c : ℝ), Z (x,c • G) = c * Z (x,G)) ∧
  ∀ x : JointTimes (j+1), (jointTree x).orderedForks →
    (jointTree x).labels = (active ∅).val →
    x.2 ∉ (jointPast x.1).map Prod.fst → x.2 ≠ 1 →
    ∀ G : JointTest (j+1) D.N,
      A (x,G) = jointOff D ht Q G (none,false) (none,true) (jointPast x.1) 0 x.2 ∧
      Z (x,G) = jointSecond D ht Q G (none,false) (none,true) (jointPast x.1) 0 1 x.2

def MoveStampStatement : Prop :=
  ∀ (D : Trial) (n : ℕ) (hn : 0 < n), D.N = n+1 →
    ∀ (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D), VarianceClockMassTransport D →
    ∀ j : ℕ, ∃ A Z, MoveStamped D ht.1 (CompactRow.ofTrial D hn ht hc) j A Z

def MoveTemperatureStatement : Prop :=
  ∀ D : Trial, 2 ≤ D.N → siteScalarBeta D ∈ Icc (D.β / Real.sqrt 2) D.β

def MoveDecisionStatement : Prop :=
  MixedOrdersStatement ∧ OrderedSlopeStatement ∧ WeakSplitIntegralStatement

def MoveUniformStatement : Prop :=
  MoveTemperatureStatement ∧ SplitIntegralStatement ∧ MoveDecisionStatement

end
end SKSharp
