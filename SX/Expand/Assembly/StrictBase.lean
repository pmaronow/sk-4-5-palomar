module
public import SX.Expand.Statements.StrictBase

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.CompactRow Scalar Cavity Thermal

theorem expStrictChart_of_parts (shape : expStrictShapeStatement) (names : ExpPhysLabelsStatement)
    (forks : ExpChartForksStatement) : expStrictChartStatement := by
  intro D j x hx
  obtain ⟨⟨hb,ho⟩,hl⟩ := shape D j x hx
  have hn := names j x
  let a : Name (JointName j) := .inl (none,false)
  let b : Name (JointName j) := .inl (none,true)
  let P := scalarPairTree a b x.2
  let S := comb (jointPast x.1)
  have hd : (S.plug P).labels.Nodup := hn.symm ▸ (emptyNames (JointName j)).nodup
  have he := S.omitsOutside_of_plug_nodup P hd (x := b) (by simp [P, scalarPairTree_labels])
  obtain ⟨hs,hq⟩ := chart_pair_geometry a b (by simp [a,b]) S x.2 he
  refine ⟨hb,ho,hl,hn,?_,(hx.2 _ (by simp)).1,hs,hq⟩
  intro q hq
  apply (hx.2 q ?_).2
  rcases (forks j x q).mp hq with rfl|⟨i,rfl⟩
  · simp
  · exact List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)

theorem expStrictFrame_of_parts (window : expStrictWindowStatement)
    (retime : ExpRetimeChartStatement) : expStrictFrameStatement := by
  intro D hc j x hx chart
  let y : JointTimes j := (varianceMap D ∘ x.1, varianceMap D x.2)
  have he := retime j x y (varianceMap D) rfl (fun _ => rfl)
  obtain ⟨l,hq,hw⟩ := window D hc j x hx
  let S := expStrictSpine D x
  have hr : (jointTree y).Reduced := comb_reduced _ _ _ _
  have hv := (jointTree x).ordered_retime (trialVarianceClock_properties D hc).2.1 chart.ordered
  refine ⟨he,hv,he.symm ▸ hr,?_,S.excludesClock_of_avoidsWindow _ _ hq hw,l,hq,?_⟩
  · rw [CompactTree.retime_labels,chart.names]
  · rw [he]
    exact S.windowForks_pairChart _ _ _ _ hw hq

theorem expStrictCurrent_of_pair (pairMean : ExpPhysPairStatement) : expStrictCurrentStatement := by
  intro D m hm hN ht hc hν j x chart
  have hd : (jointTree x).labels.Nodup := chart.names.symm ▸ (emptyNames (JointName j)).nodup
  have he := pairMean D m hm hN ht hc hν _ (jointTree x) chart.ordered hd
    (.inl (none,false)) (.inl (none,true)) (by simp)
    (by rw [chart.names]; exact active_original ..)
    (by rw [chart.names]; exact active_original ..) chart.separate
  exact he.trans (congrArg (expectedSelfOverlap D) chart.level)

end
end SKSharp
