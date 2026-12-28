module
public import SX.Move.Statements.Stamps

namespace SKSharp.Move.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical
open SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Placement SKSharp.Heat.Sites SKSharp.Scalar

noncomputable section

private theorem charge_off {D : Trial} (ht : 0 < D.ρ) (hc : WeakClock D) {O : Type} [Fintype O]
    (a b : O) (G : (O → Configuration D.N) → ℝ) (U : CompactTree (Name O)) :
    moveStampCharge D ht hc a b false G U =
      scalarClockResponse D hc ht G 0 (U.retimeClocks (varianceMap D)) *
        scalarCovariance (siteScalarBeta D) (imageProfile D) (keepPair (.inl a) (.inl b))
          (keepPair (mark 0 false) (mark 0 true)) (U.retimeClocks (varianceMap D)) := rfl

private theorem charge_second {D : Trial} (ht : 0 < D.ρ) (hc : WeakClock D) {O : Type} [Fintype O]
    (a b : O) (G : (O → Configuration D.N) → ℝ) (U : CompactTree (Name O)) :
    moveStampCharge D ht hc a b true G U =
      scalarClockResponse D hc ht G 0 (U.retimeClocks (varianceMap D)) *
        scalarThreeConnected (siteScalarBeta D) (imageProfile D) (keepPair (.inl a) (.inl b))
          (keepPair (mark 0 false) (mark 0 true)) (keepPair (mark 1 false) (mark 1 true))
          (U.retimeClocks (varianceMap D)) := rfl

private theorem off_run {D : Trial} (n : ℕ) (hn : 0 < n) (hN : D.N = n+1)
    (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D) {O : Type} [Fintype O] (a b : O) (hab : a ≠ b)
    (T : CompactTree (Name O)) (ho : T.orderedForks) (hL : T.labels = (active ∅).val)
    (p : Level) (G : (O → Configuration D.N) → ℝ) :
    T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks 0)
      (fun U => clockGateProduct (hardClockGate p) [pairClockGate 0 false] U *
        moveStampCharge D ht.1 hc a b false G U) =
    T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks 0)
      (fun U => clockGateProduct (hardClockGate p) [(mark 0 false, mark 0 true, false)] U *
        (observedCharge D ht.1 G 0 U *
          scalarFactor (CompactRow.ofTrial D hn ht hc) D.profile.val (pair a b) {0} U)) := by
  apply T.run_congr_support _ ∅ measure_empty 0 (marks 0) ho
  intro U hU
  have hUL : U.labels = (active {0}).val := markedTree_insert_labels T U hL hU.2.2.1
  have hNd : U.labels.Nodup := by
    rw [hUL]
    exact (active {0}).nodup
  have hRate : (CompactRow.ofTrial D hn ht hc).scalarRate = scalarSpeed D :=
    CompactRow.ofTrial_scalarRate D hn hN ht hc
  have hClock : (CompactRow.ofTrial D hn ht hc).levelClock = varianceMap D :=
    CompactRow.ofTrial_levelClock D hn ht hc
  have hR : scalarClockResponse D hc ht.1 G 0 (U.retimeClocks (varianceMap D)) =
      observedCharge D ht.1 G 0 U :=
    scalarClockResponse_on_physical D hc ht.1 G 0 U hU.1 hNd
  have he := scalarFactor_one_selected (CompactRow.ofTrial D hn ht hc) D.profile.val a b hab 0 U
    (forward 0 U (Deletion.from_strict hU.1)) hUL
  rw [hRate, hClock] at he
  have hF : scalarFactor (CompactRow.ofTrial D hn ht hc) D.profile.val (pair a b) {0} U =
      scalarCovariance (siteScalarBeta D) (imageProfile D) (keepPair (.inl a) (.inl b))
        (keepPair (mark 0 false) (mark 0 true)) (U.retimeClocks (varianceMap D)) := he
  rw [charge_off ht.1 hc a b G U, hR, hF]
  rfl

private theorem second_run {D : Trial} (n : ℕ) (hn : 0 < n) (hN : D.N = n+1)
    (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D) {O : Type} [Fintype O] (a b : O) (hab : a ≠ b)
    (T : CompactTree (Name O)) (ho : T.orderedForks) (hL : T.labels = (active ∅).val)
    (p : Level) (G : (O → Configuration D.N) → ℝ) :
    T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks 0 ++ marks 1)
      (fun U => clockGateProduct (hardClockGate p) (mixedSplitGates 0 1) U *
        moveStampCharge D ht.1 hc a b true G U) =
    T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks 0 ++ marks 1)
      (fun U => clockGateProduct (hardClockGate p)
        [(mark 0 false, mark 0 true, false), (mark 1 false, mark 1 true, true)] U *
        (observedCharge D ht.1 G 0 U *
          scalarFactor (CompactRow.ofTrial D hn ht hc) D.profile.val (pair a b) {0, 1} U)) := by
  apply T.run_congr_support _ ∅ measure_empty 0 (marks 0 ++ marks 1) ho
  intro U hU
  let V0 : CompactTree (Name O) := .leaf ((↑(marks (O := O) 0) : Multiset (Name O)) + T.labels)
  have hV : V0.labels = (active {0}).val := markedTree_insert_labels T V0 hL rfl
  have hMS : U.labels = (↑(marks (O := O) 1) : Multiset (Name O)) + V0.labels := by
    rw [hU.2.2.1]
    change (Multiset.ofList (marks (O := O) 0 ++ marks (O := O) 1) : Multiset (Name O)) + T.labels =
      (↑(marks (O := O) 1) : Multiset (Name O)) + ((↑(marks (O := O) 0) : Multiset (Name O)) + T.labels)
    rw [show (Multiset.ofList (marks (O := O) 0 ++ marks (O := O) 1)) =
      (↑(marks (O := O) 0) : Multiset (Name O)) + (↑(marks (O := O) 1) : Multiset (Name O)) from rfl]
    ac_rfl
  have hUL : U.labels = (active {0, 1}).val :=
    markedTree_insert_second_labels V0 U (by decide) hV hMS
  have hNd : U.labels.Nodup := by
    rw [hUL]
    exact (active {0, 1}).nodup
  have hRate : (CompactRow.ofTrial D hn ht hc).scalarRate = scalarSpeed D :=
    CompactRow.ofTrial_scalarRate D hn hN ht hc
  have hClock : (CompactRow.ofTrial D hn ht hc).levelClock = varianceMap D :=
    CompactRow.ofTrial_levelClock D hn ht hc
  have hR : scalarClockResponse D hc ht.1 G 0 (U.retimeClocks (varianceMap D)) =
      observedCharge D ht.1 G 0 U :=
    scalarClockResponse_on_physical D hc ht.1 G 0 U hU.1 hNd
  have he := scalarFactor_two_selected (CompactRow.ofTrial D hn ht hc) D.profile.val a b hab 0 1
    (by decide) U (forward 0 U (Deletion.from_strict hU.1)) hUL
  rw [hRate, hClock] at he
  have hF : scalarFactor (CompactRow.ofTrial D hn ht hc) D.profile.val (pair a b) {0, 1} U =
      scalarThreeConnected (siteScalarBeta D) (imageProfile D) (keepPair (.inl a) (.inl b))
        (keepPair (mark 0 false) (mark 0 true)) (keepPair (mark 1 false) (mark 1 true))
        (U.retimeClocks (varianceMap D)) := he
  rw [charge_second ht.1 hc a b G U, hR, hF]
  rfl

public theorem StampPhysical : SKSharp.MoveStampPhysicalStatement := by
  intro D n hn hN ht hc O _ a b hab second T ho hL p G
  dsimp only
  cases second
  · show (CompactRow.ofTrial D hn ht hc).alpha / 2 * (1:ℝ) *
        T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks 0)
          (fun U => clockGateProduct (hardClockGate p) [pairClockGate 0 false] U *
            moveStampCharge D ht.1 hc a b false G U) =
      (CompactRow.ofTrial D hn ht hc).alpha / 2 *
        T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks 0)
          (fun U => clockGateProduct (hardClockGate p) [(mark 0 false, mark 0 true, false)] U *
            (observedCharge D ht.1 G 0 U *
              scalarFactor (CompactRow.ofTrial D hn ht hc) D.profile.val (pair a b) {0} U))
    rw [off_run n hn hN ht hc a b hab T ho hL p G]
    ring
  · show (CompactRow.ofTrial D hn ht hc).alpha / 2 * (scalarSpeed D / 2) *
        T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks 0 ++ marks 1)
          (fun U => clockGateProduct (hardClockGate p) (mixedSplitGates 0 1) U *
            moveStampCharge D ht.1 hc a b true G U) =
      (CompactRow.ofTrial D hn ht hc).alpha / 2 *
        ((CompactRow.ofTrial D hn ht hc).scalarRate / 2 *
          T.run (CompactWeights.ofFree D.s (freeMeasure D)) 0 (marks 0 ++ marks 1)
            (fun U => clockGateProduct (hardClockGate p)
              [(mark 0 false, mark 0 true, false), (mark 1 false, mark 1 true, true)] U *
              (observedCharge D ht.1 G 0 U *
                scalarFactor (CompactRow.ofTrial D hn ht hc) D.profile.val (pair a b) {0, 1} U)))
    rw [second_run n hn hN ht hc a b hab T ho hL p G,
      CompactRow.ofTrial_scalarRate D hn hN ht hc]
    ring

end

end SKSharp.Move.Proofs
