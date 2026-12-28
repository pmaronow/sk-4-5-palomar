module
public import SKUpper.Route.Marked.ClockRefinedAddressMap
public import SKUpper.Marked.GenealogyVertex
public import FourPapersCommon.FiniteObservationLeafGeometry
public import FourPapersCommon.FiniteCascadeContinuationVertexGeometry
public import FourPapersCommon.FiniteCascadeContinuationLeafGeometry

@[expose] public section
noncomputable section
open FourPapersCommon FiniteTerminalGenealogy SKUpper.Marked
namespace SKUpper.Route.MarkedHeat

@[reducible] def vertexCarriesLeaf : {d : ℕ} → (T : FiniteTerminalGenealogy d) →
    FiniteCascadeRecordVertex T → ObservationLeaf T → Prop
  | _, .leaf => fun _ _ => True
  | _, .advance T => advanceVertexReadout (fun _ => True) (vertexCarriesLeaf T)
  | _, .fork T U => forkVertexReadout (fun _ => True)
      (fun v => Sum.elim (vertexCarriesLeaf T v) (fun _ => False))
      (fun v => Sum.elim (fun _ => False) (vertexCarriesLeaf U v))

private def firstLeaf : {d : ℕ} → (T : FiniteTerminalGenealogy d) → ObservationLeaf T
  | _, .leaf => PUnit.unit
  | _, .advance U => firstLeaf U
  | _, .fork T _ => Sum.inl (firstLeaf T)

theorem vertexCarriesLeaf_exists {d : ℕ} (T : FiniteTerminalGenealogy d) (v : FiniteCascadeRecordVertex T) :
    ∃ i, vertexCarriesLeaf T v i := by
  induction T with
  | leaf => exact ⟨firstLeaf _,trivial⟩
  | advance T ih =>
    cases v with
    | root => exact ⟨firstLeaf _,trivial⟩
    | child v => exact ih v
  | fork T U ht hu =>
    cases v with
    | root => exact ⟨firstLeaf _,trivial⟩
    | left v => obtain ⟨i,hi⟩ := ht v; exact ⟨Sum.inl i,hi⟩
    | right v => obtain ⟨i,hi⟩ := hu v; exact ⟨Sum.inr i,hi⟩

private theorem terminalMeet_depth_le {d : ℕ} (T : FiniteTerminalGenealogy d) (i l : ObservationLeaf T) :
    observationCommonLevel T i l ≤ d := by
  rw [← observationLeaf_commonPathDepth]
  exact finiteCascadeCommonPathDepth_le _ _ _

theorem clockCommonDepth_of_descendants {d : ℕ} (T : FiniteTerminalGenealogy d)
    (v w : FiniteCascadeRecordVertex T) (i l : ObservationLeaf T)
    (hv : vertexCarriesLeaf T v i) (hw : vertexCarriesLeaf T w l) :
    finiteCascadeCommonPathDepth T v w = max (max v.depth w.depth) (observationCommonLevel T i l) := by
  induction T with
  | leaf => cases v; cases w; rfl
  | @advance d T ih =>
    cases v with
    | root =>
      rw [finiteCascadeCommonPathDepth_root_left]
      change _ = max (max (d+1) w.depth) (observationCommonLevel _ i l)
      rw [max_eq_left w.depth_le,max_eq_left (terminalMeet_depth_le _ i l)]
    | child v =>
      cases w with
      | root =>
        rw [finiteCascadeCommonPathDepth_root_right]
        change _ = max (max v.depth (d+1)) (observationCommonLevel _ i l)
        rw [max_eq_right (v.depth_le.trans (Nat.le_succ d)),max_eq_left (terminalMeet_depth_le _ i l)]
      | child w => exact ih v w i l hv hw
  | @fork d T U ht hu =>
    cases v with
    | root =>
      rw [finiteCascadeCommonPathDepth_root_left]
      change _ = max (max d w.depth) (observationCommonLevel _ i l)
      rw [max_eq_left w.depth_le,max_eq_left (terminalMeet_depth_le _ i l)]
    | left v =>
      cases i with
      | inr i => exact False.elim hv
      | inl i =>
        cases w with
        | root =>
          rw [finiteCascadeCommonPathDepth_root_right]
          change _ = max (max v.depth d) (observationCommonLevel (.fork T U) (Sum.inl i) l)
          rw [max_eq_right v.depth_le,max_eq_left (terminalMeet_depth_le _ _ _)]
        | left w => cases l with
                    | inl l => exact ht v w i l hv hw
                    | inr l => exact False.elim hw
        | right w => cases l with
                     | inl l => exact False.elim hw
                     | inr l => exact (max_eq_right (max_le v.depth_le w.depth_le)).symm
    | right v =>
      cases i with
      | inl i => exact False.elim hv
      | inr i =>
        cases w with
        | root =>
          rw [finiteCascadeCommonPathDepth_root_right]
          change _ = max (max v.depth d) (observationCommonLevel (.fork T U) (Sum.inr i) l)
          rw [max_eq_right v.depth_le,max_eq_left (terminalMeet_depth_le _ _ _)]
        | left w => cases l with
                    | inr l => exact False.elim hw
                    | inl l => exact (max_eq_right (max_le v.depth_le w.depth_le)).symm
        | right w => cases l with
                     | inr l => exact hu v w i l hv hw
                     | inl l => exact False.elim hw

end SKUpper.Route.MarkedHeat
