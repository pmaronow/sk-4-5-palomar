module
public import SX.Move.Statements.Strict

namespace SKSharp.Move.Proofs

open SKSharp.Heat.Placement SKSharp.Heat.MarkedNames

private theorem prefix_lt_of_bound {P : Type} (B : Observations (Name P)) (t v : Paper.Overlap)
    (hB : ∀ z ∈ B.map Prod.fst, z ≤ t) (htv : t < v) :
    ∀ z ∈ (0 : Paper.Overlap) :: B.map Prod.fst, z < v := by
  intro z hz
  rcases List.mem_cons.mp hz with rfl | hz
  · exact lt_of_le_of_lt unitInterval.nonneg' htv
  · exact lt_of_le_of_lt (hB z hz) htv

private theorem comb_strict_above {P : Type} (a b : P) (B : Observations (Name P))
    (t q v : Paper.Overlap)
    (hB : ∀ z ∈ B.map Prod.fst, z ≤ t) (htv : t < v)
    (hq : StrictAt 0 (combTree (.inl a) (.inl b) q B)) :
    StrictAt 0 (combTree (.inl a) (.inl b) v B) := by
  have hq' := (comb_order _ _ _ _ _).mp hq
  rw [← List.cons_append] at hq'
  have hpre := (List.pairwise_append.mp hq').1
  have hfin : List.Pairwise (· < ·) ((0 : Paper.Overlap) :: (B.map Prod.fst ++ [v])) := by
    rw [← List.cons_append, List.pairwise_append]
    refine ⟨hpre, List.pairwise_singleton _ _, ?_⟩
    intro z hz w hw
    rw [List.mem_singleton] at hw
    subst hw
    exact prefix_lt_of_bound B t w hB htv z hz
  exact (comb_order _ _ _ _ _).mpr hfin

public theorem PhysicalChart : SKSharp.MovePhysicalChartStatement := by
  intro P _ a b B t q hB htq
  dsimp only
  intro hq hL v htv
  refine ⟨comb_strict_above a b B t q v hB htv hq, ?_⟩
  rw [comb_labels] at hL
  rw [comb_labels]
  exact hL

end SKSharp.Move.Proofs
