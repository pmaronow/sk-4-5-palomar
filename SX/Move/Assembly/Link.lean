module
public import SX.Move.Statements.Link
public import SX.Move.Assembly.Continuation

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity

theorem moveChildIgnore (hs : MoveSendStatement) (ha : MoveAugmentTestStatement) :
    MoveChildIgnoreStatement := by
  intro D j x G hG c z z' he
  have hi := (hs j).1.injective
  have h := ha D _ G _ _ hG x.2 (z ∘ moveSend) (z' ∘ moveSend)
    (fun o hn hn' => he (moveSend o) (hi.ne hn) (hi.ne hn'))
  exact congrArg (c * ·) h

theorem moveBottomContinuous_of_parts (hs : MoveStageStatement)
    (hc : MoveChildContinuousStatement) : MoveBottomContinuousStatement := by
  intro D j Z hZ
  exact hZ.comp (((hs j).1.comp (continuous_fst.prodMk continuous_fst.snd)).prodMk (hc D j))

theorem moveAlign_of_parts (hs : MoveSendStatement) (hr : MoveOldRenameStatement)
    (hnames : MoveNamesStatement) (htree : MoveStrictTreeStatement)
    (hau : MoveAugmentLabelsStatement) : MoveAlignStatement := by
  intro D n hn hN ht hc Q j A Z hAZ x hx G
  let e := jointInclusion (JointName j)
  let a : JointName j := (none,false)
  let b : JointName j := (none,true)
  let B := jointPast x.1
  let B' := jointAugment B x.2
  let J := moveInjected D x G
  obtain ⟨hT,hp,_,_,hw⟩ := htree D j x hx
  have ho : StrictAt 0 (combTree (.inl (e a)) (.inl (e b)) x.2
      (renameObservations (renameObserved e) B)) := by
    rw [comb_order,renameObservations_clocks]
    exact (comb_order _ _ _ _ _).mp hT
  have hcont : Continuous (fun v => Z (moveStage x v,moveChild D x G)) :=
    hAZ.2.1.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have : NeBot (𝓝[>] x.2) := nhdsGT_neBot_of_exists_gt ⟨1,hp⟩
  have hlim : Tendsto (jointSecond D ht.1 Q J (e a) (e b) B' 0 1)
      (𝓝[>] x.2) (𝓝 (moveBottom D Z (x,G))) := by
    apply (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin (s := Ioi x.2),mem_nhdsWithin_of_mem_nhds
      (Iio_mem_nhds hp)] with v hv hv'
    have hE := (hs j).2 x v
    have hnew := (hw v hv).1.2
    have haug := (augmentedComb_strict _ _ (.inl (.inr false)) (.inl (.inr true)) _ ho hv).2
    have he := hr D n hn hN ht hc _ _ moveSend (hs j).1 J (e a) (e b)
      (e.injective.ne (by simp [a,b])) B' v haug (hau _ a b B x.2 (hnames j x) v)
    dsimp only [B',B] at he
    rw [hE] at he
    exact (hAZ.2.2.2 _ hnew (hnames _ _) (hw v hv).2 (ne_of_lt hv') _).2.trans
      (he hnew (hnames _ (moveStage x v))).symm
  exact hlim.limUnder_eq.symm

theorem moveLinked_of_parts (hp : MovePathStatement) (ha : MoveAlignStatement)
    (hi : MoveChildIgnoreStatement) (hb : MoveBottomContinuousStatement)
    (hs : MoveSecantStatement) : MoveLinkedStatement := by
  intro D n hn hN ht hc hm j
  obtain ⟨A,Z,hAZ,hI⟩ := hp D n hn hN ht hc hm j
  refine ⟨A,Z,hAZ,hI,hs D hc j A Z hI,hb D j Z hAZ.2.1,
    ha D n hn hN ht hc j A Z hAZ,?_⟩
  intro x hx G hG w hw F
  have hF := hi D j x G hG w⁻¹
  refine ⟨hF,?_,fun v hv hv' => hI x hx v hv hv' F hF⟩
  dsimp only [F,moveBottom]
  rw [hAZ.2.2.1, mul_inv_cancel_left₀ hw.ne']

theorem moveSlope_of_linked (h : MoveLinkedStatement) : OrderedSlopeStatement := by
  intro D n hn hN ht hc hm j Q e a b
  obtain ⟨A,Z,_,_,_,hcZ,he,_⟩ := h D n hn hN ht hc hm j
  exact ⟨moveBottom D Z,hcZ.continuousOn,fun x hx G _ => he x hx G⟩

theorem moveTemperature : MoveTemperatureStatement := by
  intro D hN
  have h := speedBounds D hN
  have hb := D.positiveBeta.le
  constructor
  · simpa only [siteScalarBeta,Real.sqrt_div (sq_nonneg D.β),Real.sqrt_sq hb] using
      Real.sqrt_le_sqrt h.1
  · simpa only [siteScalarBeta,Real.sqrt_sq hb] using Real.sqrt_le_sqrt h.2

end
end SKSharp
