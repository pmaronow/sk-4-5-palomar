module
public import SX.Expand.Statements.PhysicalBase
public import HeatPairTrialMarginal

namespace SKSharp.Expand.Proofs

open MeasureTheory SKUpper SKSharp.Heat SKSharp.Heat.Spine SKSharp.Heat.Sites SKSharp.Thermal
open CompactShape
open scoped Classical

private theorem namedEval_eq_namedTrialEndpoint {X : Type} (D : Trial) (ht : 0 < D.ρ)
    (T : CompactTree X) (ho : T.orderedForks) (M : Finset X) {x y : X}
    (hx : x ∈ M) (hy : y ∈ M) (F : SKSharp.Path.PairSpin D → ℝ) :
    T.namedEval (trialCompleted D ht) D.profile.val D.s (fun w => F (w x, w y)) =
      namedTrialEndpoint D ht M (fun a => F (readAssignment a x, readAssignment a y)) T := by
  unfold CompactTree.namedEval namedTrialEndpoint endpointValue
  dsimp only
  rw [CompactShape.clip_eq _ _ _ (Sites.forward 0 T (Deletion.from_strict ho)), mapClocks_id]
  apply integral_congr_ae (.of_forall fun z => ?_)
  rw [read_mem _ hx, read_mem _ hy]

public theorem PhysicalNamedMarginal : SKSharp.ExpPhysNamedMarginalStatement := by
  intro D m hm hN ht hc hν X T ho hd x y hxy hx hy hs F
  have hxM : x ∈ ({x, y} : Finset X) := Finset.mem_insert_self x {y}
  have hyM : y ∈ ({x, y} : Finset X) := Finset.mem_insert_of_mem (Finset.mem_singleton_self y)
  rw [namedEval_eq_namedTrialEndpoint D ht.1 T ho {x, y} hxM hyM F]
  exact trialNamedEndpoint_pair D hm hN ht hc hν T ho hd hxy hx hy hs F

end SKSharp.Expand.Proofs
