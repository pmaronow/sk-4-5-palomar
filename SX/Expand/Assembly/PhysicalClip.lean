module
public import SX.Expand.Statements.PhysicalClip

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.Spine Thermal UpperFlank
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c

theorem expPhysFourComb_of_parts (side : ExpPhysOneSideStatement)
    (split : ExpPhysForkSplitStatement) : ExpPhysFourCombStatement := by
  intro D ht q p hqp F G
  obtain ⟨chart,hF⟩ := side D q p hqp
  have h := split D ht (Fin 4) (expPhysOne q) 2 3 p chart (expPhysFirst D F) (hF F).1 G
  simp only [(hF F).2] at h
  exact h

theorem expPhysFour_of_parts (off : ExpPhysFourCombStatement) (star : ExpPhysFourStarStatement) :
    ExpPhysFourStatement := by
  intro D ht q p hqp F G
  obtain ⟨hi,h⟩ := off D ht q p hqp F G
  refine ⟨hi,?_⟩
  unfold jointClipTree
  split_ifs with he
  · subst p
    exact star D ht q F G
  · exact h

set_option maxHeartbeats 500000 in
theorem expPhysClipMoments_of_parts (four : ExpPhysFourStatement)
    (projection : ExpPhysClipProjectionStatement) (center : ExpPhysClipCenterStatement)
    (transfer : ExpPhysOverlapTransferStatement) : ExpPhysClipMomentsStatement := by
  intro D ht H hH q p hqp F
  let L := projectedClipAt D H q
  have hm : Measurable L := mfix (projectedClipAt_joint D ht H) q
  have he (G : Path.PairSpin D → ℝ) : expPhysFour D q p F G =
      fun ω : Sample D => L ω * pathPairRead D p G ω := by
    funext ω
    exact congrArg (· * pathPairRead D p G ω) (projection D H q ω)
  have hi (G : Path.PairSpin D → ℝ) := (four D ht q p hqp F G).1
  simp_rw [he] at hi ⊢
  have hone (ω : Path.Point D) : pathPairRead D p (fun _ => 1) ω = 1 := by
    unfold pathPairRead
    rw [integral_const,probReal_univ,one_smul]
  have hy : (∫ ω : Sample D, L ω * pathPairRead D p (fun _ => 1) ω ∂physicalLaw D) = 0 := by
    refine Eq.trans ?_ (center D ht H hH q).2
    apply integral_congr_ae (.of_forall fun ω => ?_)
    exact (congrArg (L ω * ·) (hone ω)).trans (mul_one _)
  obtain ⟨_,_,_,hx⟩ := transfer D ht p L hm (hi _) (hi _)
  rw [hy,mul_zero,sub_zero] at hx
  refine ⟨hy,hx.trans ?_⟩
  have hb := mcq D p
  exact (integralCompletion (physicalLaw D) (hm.mul hb)).trans
    (integral_congr_ae (.of_forall fun ω => mul_comm (L ω) (centeredSelf D p ω)))

theorem expPhysClipSeed_of_parts (side : ExpPhysOneSideStatement)
    (four : ExpPhysFourStatement) (moments : ExpPhysClipMomentsStatement) : ClipSeedStatement := by
  intro D ht _hN _hc _mass H hH q _hq p _hp hqp
  let F := expPhysSampleClip D H q
  obtain ⟨hy,hx⟩ := moments D ht.1 H hH q p hqp
  have hy' := (four D ht.1 q p hqp F (fun _ => 1)).2.trans hy
  simp only [mul_one] at hy'
  refine ⟨?_,((side D q p hqp).2 F).1,hy',?_⟩
  · intro π w
    simp only [centeredPairClipAt,overlap_eq]
  · exact (four D ht.1 q p hqp F (fun z => overlap D.N z.1 z.2)).2.trans hx

theorem expPhysClip_of_parts (split : ExpPhysForkSplitStatement)
    (transfer : ExpPhysOverlapTransferStatement) (side : ExpPhysOneSideStatement)
    (star : ExpPhysFourStarStatement) (projection : ExpPhysClipProjectionStatement)
    (center : ExpPhysClipCenterStatement) : ExpPhysClipStatement :=
  let four := expPhysFour_of_parts (expPhysFourComb_of_parts side split) star
  ⟨four,expPhysClipSeed_of_parts side four
    (expPhysClipMoments_of_parts four projection center transfer)⟩

end
end SKSharp
