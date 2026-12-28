module
public import SX.Move.Statements.Delete

public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity

theorem moveDeleteRun_of_parts (hg : MoveGuardStatement) (hp : MovePayloadStatement) :
    MoveDeleteRunStatement := by
  intro D ht hc hm O _ G a b i l S hS p keep T U h ho hu
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  let xs := marks (O := O) i ++ marks l
  let w := CompactWeights.ofFree D.s (freeMeasure D)
  let f := moveGuard D ht G a b i l S p
  have hν := trialFree_atomless D (CompactRow.trialVarianceClock_properties D hc).2.1 hm
  have hmass : D.s + (freeMeasure D).real univ = 1 := by
    rw [measureReal_def,show freeMeasure D univ = ENNReal.ofReal (1-D.s) from
      parisiFreeMeasure_univ D.profile.val D.s,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (D.floorRange.2.trans (by norm_num)))]
    ring
  have hk : ∀ z ∈ xs, keep z := by
    intro z hz
    simp only [xs,marks,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    · exact h.first _
    · exact h.first _
    · exact h.second _
    · exact h.second _
  have hU := CompactTree.trimKeep_facts keep 0 T ho U hu
  have hsub : U.labels ≤ T.labels := hU.labels.le.trans (Multiset.filter_le _ _)
  calc
    _ = T.run w 0 xs (fun B => f ((B.trimKeep keep).getD U)) := by
      apply T.run_congr_support w ∅ measure_empty 0 xs ho
      intro V hv
      have ha : Sum.inl a ∈ V.labels := hv.2.2.1.symm ▸ Multiset.mem_add.mpr (Or.inr h.left)
      obtain ⟨W,hw⟩ := keep_member keep _ h.ka V ha
      rw [hw,Option.getD_some]
      exact hp D ht hc O G a b i l S hS p keep T V W h hv.1 hv.2.2.1 hw
    _ = U.run w 0 xs f := Deletion.run_trimKeep hmass hν (Deletion.from_strict ho) hu hk
      (hg D ht hc O G a b i l S p) U
    _ = _ := by
      apply U.run_congr_support w ∅ measure_empty 0 xs hU.ordered
      intro V hv
      have hV : V.labels.Nodup := hv.2.2.1.symm ▸
        Multiset.nodup_of_le (add_le_add le_rfl hsub) h.names
      dsimp only [f,moveGuard]
      rw [ite_eq_left hV,mixedRowCharge,
        clippedProductMoment_eq D ht G S V (forward 0 V (Deletion.from_strict hv.1))]
      rfl

theorem moveDeleteProjection : MoveDeleteProjectionStatement := by
  intro D ht hc hm O _ G J a b i l M p q keep T U h hM ho hU
  let C := ∑ z, ‖G z‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb (z) : ‖G z‖ ≤ C := Finset.single_le_sum (f := fun w => ‖G w‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ z)
  have hν := trialFree_atomless D (CompactRow.trialVarianceClock_properties D hc).2.1 hm
  exact mixedProjectedRun_trim D hc ht hν G hC hb p q a b i l M T U ho keep hU h.left
    h.ka h.kb h.first h.second hM.1 hM.2.1 hM.2.2 h.names

theorem moveDeleteOriginal_of_parts (hr : MoveDeleteRunStatement)
    (hp : MoveDeleteProjectionStatement) : MoveDeleteOriginalStatement := by
  intro D ht hc hm O _ G a b i l M p keep T U h hM ho hU
  let C := ∑ z, ‖G z‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb (z) : ‖G z‖ ≤ C := Finset.single_le_sum (f := fun w => ‖G w‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ z)
  have hν := trialFree_atomless D (CompactRow.trialVarianceClock_properties D hc).2.1 hm
  have he := mixedOriginalResidual_sub D hc ht hν G hC hb p a b i l M
  rw [he T ho,he U (CompactTree.trimKeep_facts keep 0 T ho U hU).ordered,
    hr D ht hc hm O G a b i l _ (Finset.Subset.refl _) p keep T U h ho hU,
    hp D ht hc hm O G G a b i l M p p keep T U h hM ho hU]

theorem moveDeleteAugmented_of_parts (hr : MoveDeleteRunStatement)
    (hp : MoveDeleteProjectionStatement) : MoveDeleteAugmentedStatement := by
  intro D ht hc hm O _ G a b c d i l M p htop keep K J h
  have : NeBot (𝓝[>] p) := nhdsGT_neBot_of_exists_gt ⟨1,htop⟩
  let C := ∑ z, ‖G z‖
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hb (z) : ‖G z‖ ≤ C := Finset.single_le_sum (f := fun w => ‖G w‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_univ z)
  have hν := trialFree_atomless D (CompactRow.trialVarianceClock_properties D hc).2.1 hm
  let F := augmentedMixedTest D G p c d
  let L := mixedRowCharge D ht F a b i l {i}
  have he := mixedAugmentedResidual_sub D hc ht hν G hC hb p a b c d i l M
  rw [he,he]
  apply congrArg₂ (· - ·)
  · have hlim (V : RightFrame (Name O) (marks i ++ marks l)) :=
      V.rightLimit D hν p (mixedSplitGates i l) L (mixedRowCharge_cont D hc ht F a b i l {i})
        (mixedRowCharge_admissible D hc ht F a b i l {i} (mul_nonneg hC (by norm_num))
          (augmentedMixedTest_bound D G p c d hC hb))
    apply tendsto_nhds_unique_of_eventuallyEq (hlim K) (hlim J)
    filter_upwards [h] with v hv
    obtain ⟨hk,_,ho,hu⟩ := hv
    have hJ := (CompactTree.trimKeep_facts keep 0 _ ho _ hu).ordered
    exact (mixedRowCharge_run_eq_normalized D ht F a b i l {i} _ ho v).trans
      ((hr D ht hc hm O F a b i l {i} (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
        v keep _ _ hk ho hu).trans (mixedRowCharge_run_eq_normalized D ht F a b i l {i} _ hJ v).symm)
  · have hlim := mixedProjectedRun_right_exact D hc ht hν G hC hb p p a b i l M
    apply tendsto_nhds_unique_of_eventuallyEq (hlim K) (hlim J)
    filter_upwards [h] with v hv
    exact hp D ht hc hm O G F a b i l M p v keep _ _ hv.1 hv.2.1 hv.2.2.1 hv.2.2.2

theorem moveDelete_of_parts (h : MoveDeletePartsStatement) : MoveDeleteStatement := by
  have hr := moveDeleteRun_of_parts h.1 h.2
  exact ⟨hr,moveDeleteProjection,moveDeleteOriginal_of_parts hr moveDeleteProjection,
    moveDeleteAugmented_of_parts hr moveDeleteProjection⟩

end
end SKSharp
