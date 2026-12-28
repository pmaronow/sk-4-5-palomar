module
public import SX.Expand.Statements.PhysicalSpine

@[expose] public section

open MeasureTheory Set QuantitativePaper QuantitativeFollowup SKUpper
open scoped Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Sites Heat.Placement Heat.Spine Thermal

theorem expPhysReadout_of_parts (labels : ExpPhysLabelsStatement) (data : ExpPhysJointDataStatement)
    (split : ExpPhysForkSplitStatement) (transfer : ExpPhysOverlapTransferStatement) :
    ExpPhysReadoutStatement := by
  intro D ht j x hx G hG
  let S := comb (jointPast x.1)
  have hchart := data j x hx (labels j x)
  have hF := split D ht (JointName j) S (none,false) (none,true) x.2 hchart G hG
  obtain ⟨hY,hy⟩ := hF (fun _ => 1)
  obtain ⟨hX,hx'⟩ := hF (fun z => overlap D.N z.1 z.2)
  simp only [mul_one] at hy
  obtain ⟨hi,hb,he,hm⟩ := transfer D ht x.2 _ (rawPrefixRead_measurable D S G) hY hX
  refine ⟨hi,hb,hy.trans he,?_⟩
  exact (congrArg₂ (fun u v => u - expectedSelfOverlap D x.2 * v) hx' hy).trans hm

theorem expPhysSpineReadout_of_readout (readout : ExpPhysReadoutStatement) :
    SpineReadoutStatement := by
  intro D ht _hN _hc _mass j x hx G hG
  obtain ⟨hi,_,hy,hm⟩ := readout D ht.1 j x hx.1 G hG
  exact ⟨hi,hy,hm⟩

theorem expPhysContinuation_of_readout (readout : ExpPhysReadoutStatement) :
    ExpPhysContinuationStatement := by
  intro D ht j u p r hp hr G hG
  exact (readout D ht j (u,p) hp G hG).2.2.1.trans
    (readout D ht j (u,r) hr G hG).2.2.1.symm

theorem expPhysPrune_of_parts (labels : ExpPhysLabelsStatement) (data : ExpPhysJointDataStatement)
    (readout : ExpPhysReadoutStatement) : ExpPhysPruneStatement := by
  intro D ht j x hx G R hR hG keep hk
  obtain ⟨_,_,_,hs,hn,hold⟩ := data j x hx (labels j x)
  have hignore : IgnoresMovingPair (D := D) G (none,false) (none,true) :=
    fun f g h => hG f g (fun o ho => h o (hR o ho).1 (hR o ho).2)
  obtain ⟨hi,hb,hy,hm⟩ := readout D ht j x hx G hignore
  have he := rawPrefixRead_trim D ht (comb (jointPast x.1)) hs G R hG
    (fun o ho => hold o (hR o ho).1 (hR o ho).2) hn keep hk
  have he' := he.mul (Filter.EventuallyEq.refl (ae (Path.law D))
    (fun ω : Path.Point D => centeredSelf D x.2 ω))
  exact ⟨he,hi.congr he,hb.congr he',hy.trans (integral_congr_ae he),
    hm.trans (integral_congr_ae he')⟩

theorem expPhysSpine_of_parts (labels : ExpPhysLabelsStatement) (data : ExpPhysJointDataStatement)
    (split : ExpPhysForkSplitStatement) (transfer : ExpPhysOverlapTransferStatement) :
    ExpPhysSpineStatement :=
  let h := expPhysReadout_of_parts labels data split transfer
  ⟨h,expPhysSpineReadout_of_readout h,expPhysContinuation_of_readout h,
    expPhysPrune_of_parts labels data h⟩

end
end SKSharp
