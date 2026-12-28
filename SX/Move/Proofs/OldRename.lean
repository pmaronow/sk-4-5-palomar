module
public import SX.Move.Statements.Link
public import ShortMixedRightRow
public import ShortMixedRelabel
public import ShortMixedInjectionCompare
public import ShortMixedObservable

namespace SKSharp.Move.Proofs

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical
open SKSharp.Heat SKSharp.Heat.MarkedNames SKSharp.Heat.Placement SKSharp.Heat.Sites
open SKSharp.Scalar Cavity CompactRow CompactShape Thermal

private theorem oldRename_mixed {P : Type} [Fintype P] (D : Trial) {n : ℕ} (hn : 0 < n)
    (hN : D.N = n + 1) (ht : D.ρ ∈ Ioo (0:ℝ) 1) (hc : WeakClock D)
    (G : (P → Configuration D.N) → ℝ) (a b : P) (hab : a ≠ b)
    (T : CompactTree (Name P)) (hT : T.orderedForks) (hL : T.labels = (active ∅).val)
    (q : ClockLevel) :
    linearResponseSecond D ht.1 (CompactRow.ofTrial D hn ht hc) G a b T 0 1 q =
      (CompactRow.ofTrial D hn ht hc).scalarRate / 2 *
        normalizedMixedRun D ht.1 G a b 0 1 {0} T q := by
  rw [linearResponseSecond_stampedRun D hn hN ht hc G a b hab 0 1 (by decide) T hT hL q,
    ofTrial_scalarRate D hn hN ht hc]
  congr 1
  unfold normalizedMixedRun
  apply T.run_congr_support (.ofFree D.s (freeMeasure D)) ∅ measure_empty 0 (marks 0 ++ marks 1) hT
  intro U hu
  rw [mixedRowCharge, clippedProductMoment_eq D ht.1 G {0} U (forward 0 U (Deletion.from_strict hu.1))]
  rfl

public theorem OldRename : SKSharp.MoveOldRenameStatement := by
  intro D n hn hN ht hc P R _ _ e he G a b hab B v
  dsimp only
  intro hTo hTl hVo hVl
  have hV : combTree (Sum.inl (e a)) (Sum.inl (e b)) v (renameObservations (renameObserved e) B) =
      (combTree (Sum.inl a) (Sum.inl b) v B).rename (renameObserved e) :=
    (combTree_rename (renameObserved e) (Sum.inl a) (Sum.inl b) v B).symm
  have hNodup : ((↑(marks (O := P) 0 ++ marks (O := P) 1) : Multiset (Name P)) +
      (combTree (Sum.inl a) (Sum.inl b) v B).labels).Nodup := by
    rw [active_append_marks 0 1 (by decide) _ hTl]
    exact (active _).nodup
  have hab' : e a ≠ e b := fun h => hab (he.1 h)
  unfold jointSecond
  rw [oldRename_mixed D hn hN ht hc G a b hab _ hTo hTl v,
    oldRename_mixed D hn hN ht hc (fun w => G (w ∘ e)) (e a) (e b) hab' _ hVo hVl v, hV,
    normalizedMixedRun_rename D ht.1 G e he.1 a b 0 1 {0}
      (combTree (Sum.inl a) (Sum.inl b) v B) hTo hNodup v]

end SKSharp.Move.Proofs
