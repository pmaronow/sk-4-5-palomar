module
public import SX.Move.Statements.Continuation
public import SX.Move.Statements.Strict

@[expose] public section

open MeasureTheory Set Filter QuantitativePaper QuantitativeFollowup SKUpper
open scoped Topology Classical

namespace SKSharp
noncomputable section
open Heat Heat.MarkedNames Heat.Placement Heat.Sites Scalar Cavity

theorem moveDense_of_trace (h : OrderedTraceStatement) : MoveDenseStatement := by
  intro D n hn hN ht hc hm j
  exact (h D n hn hN ht hc hm j 3 (Finset.range 4) le_rfl (Finset.card_range _)).1

theorem moveInterior_of_parts (hs : SplitIntegralStatement)
    (hnames : MoveNamesStatement) (hTree : MoveStrictTreeStatement)
    (hopen : MoveOpenCurveStatement) : MoveInteriorStatement := by
  intro D n hn hN ht hc hm j A Z hAZ x hx v htv hv G hG
  have hcont : Continuous (moveCurve D hc Z x G) :=
    hAZ.2.1.comp ((continuous_const.prodMk ((trialClockEquiv D hc).symm.continuous.comp
      (continuous_projIcc : Continuous kernelLevel))).prodMk continuous_const)
  refine ⟨hcont.intervalIntegrable _ _, ?_⟩
  rcases htv.eq_or_lt with rfl | htv
  · simp
  obtain ⟨_,htop,hlast,hle,hstrict⟩ := hTree D j x hx
  let B := jointPast (moveStage x x.2).1
  let Q := CompactRow.ofTrial D hn ht hc
  let a : JointName (j+1) := (none,false)
  let b : JointName (j+1) := (none,true)
  let f := jointOff D ht.1 Q G a b B 0
  let g := jointSecond D ht.1 Q G a b B 0 1
  have hread (w : Level) (hw : x.2 < w) (hw' : w < 1) :
      A (moveStage x w,G) = f w ∧ Z (moveStage x w,G) = g w :=
    hAZ.2.2.2 _ (hstrict w hw).1.2 (hnames _ _) (hstrict w hw).2 hw'.ne G
  have hi := hs D n hn hN ht hc hm _ G a b (by simp [a,b]) hG B x.2 v hlast hle htv hv
    (hstrict v htv).1 (hnames _ (moveStage x v)) 0 1 zero_ne_one
  have : NeBot (𝓝[>] x.2) := nhdsGT_neBot_of_exists_gt ⟨v,htv⟩
  have hct : Continuous (fun w => A (moveStage x w,G)) :=
    hAZ.1.comp ((continuous_const.prodMk continuous_id).prodMk continuous_const)
  have hbot : Tendsto f (𝓝[>] x.2) (𝓝 (A (moveStage x x.2,G))) := by
    apply (hct.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds htop)]
      with w hw hw'
    exact (hread w hw hw').1
  have hclock : (varianceMap D x.2 : ℝ) ≤ (varianceMap D v : ℝ) := (hc.2.2.2.2.1 htv).le
  rw [(hread v htv hv).1, ← hbot.limUnder_eq]
  refine Eq.trans ?_ hi.2.2.2
  apply intervalIntegral.integral_congr_Ioo_of_le hclock
  intro u hu
  have hp := hopen D hc x.2 v htv u hu
  exact (hread _ hp.1 (hp.2.trans hv)).2

theorem movePath_of_parts (hd : MoveDenseStatement) (ha : MoveStampStatement)
    (hs : MoveStageStatement) (hi : MoveInteriorStatement) (hp : MovePassStatement) :
    MovePathStatement := by
  intro D n hn hN ht hc hm j
  obtain ⟨A,Z,hAZ⟩ := ha D n hn hN ht hc hm j
  exact ⟨A,Z,hAZ,hp D hc j A Z (hs j).1 (hd D n hn hN ht hc hm j) hAZ.1 hAZ.2.1
    (hi D n hn hN ht hc hm j A Z hAZ)⟩

theorem moveWeak_of_parts (hp : MovePathStatement) (hs : MoveStageStatement)
    (hnames : MoveNamesStatement) (htree : MoveStrictTreeStatement)
    (hl : MoveLabelsStatement) : WeakSplitIntegralStatement := by
  intro D n hn hN ht hc hm j Q ψ a b V U
  obtain ⟨A,Z,hAZ,hInt⟩ := hp D n hn hN ht hc hm j
  refine ⟨A,Z,hAZ.1.continuousOn,hAZ.2.1.continuousOn,?_,?_⟩
  · intro y hy hlt G _ i l hil
    obtain ⟨x,hx,he,_,hv⟩ := (hs j).2.2 D (· < ·) y hy
    have hlst : y.1 (Fin.last j) = x.2 :=
      (congrArg (fun z : JointTimes (j+1) => z.1 (Fin.last j)) he).trans ((hs j).2.1 x _)
    obtain ⟨hT,hout⟩ := (htree D j x hx).2.2.2.2 y.2 (hlst ▸ hlt)
    have ho : (jointTree y).orderedForks := (congrArg (fun z => (jointTree z).orderedForks) he).mpr hT.2
    have heq : y.2 ∉ (jointPast y.1).map Prod.fst :=
      (congrArg (fun z : JointTimes (j+1) => z.2 ∉ (jointPast z.1).map Prod.fst) he).mpr hout
    have hz := hAZ.2.2.2 y ho (hnames _ _) heq hv.ne G
    have hr := hl D ht.1 n Q _ G a b (by simp [a,b]) (jointPast y.1) y.2 ho (hnames _ y)
    exact ⟨hz.1.trans (hr.1 i).symm,hz.2.trans (hr.2 i l hil).symm⟩
  · intro y hy G hG
    obtain ⟨x,hx,he,hle,hv⟩ := (hs j).2.2 D (· ≤ ·) y hy
    have hlst : y.1 (Fin.last j) = x.2 :=
      (congrArg (fun z : JointTimes (j+1) => z.1 (Fin.last j)) he).trans ((hs j).2.1 x _)
    intro t r s f
    dsimp only [r,s,t,f]
    rw [hlst,he]
    exact hInt x hx y.2 hle hv G hG

theorem moveSecant : MoveSecantStatement := by
  intro D hc j A Z h x hx p q hp hpq hq G hG r s z f
  obtain ⟨hi,ei⟩ := h x hx p hp (hpq.trans hq) G hG
  obtain ⟨hk,ek⟩ := h x hx q (hp.trans hpq.le) hq G hG
  have hcst : IntervalIntegrable (fun _ => z) volume r s := intervalIntegrable_const
  refine ⟨sub_pos.mpr (hc.2.2.2.2.1 hpq),(hi.symm.trans hk).sub hcst,?_⟩
  dsimp only [f]
  rw [intervalIntegral.integral_sub (hi.symm.trans hk) hcst,
    ← intervalIntegral.integral_interval_sub_left hk hi, ei, ek,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

end
end SKSharp
