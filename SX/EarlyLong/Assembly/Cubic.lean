module
public import SX.EarlyLong.Statements.Cubic
public import UActualMoments

@[expose] public section
open Filter MeasureTheory Set SKUpper
open scoped Classical
namespace SKSharp.EL
noncomputable section
open Heat Heat.Sites Heat.Placement Cavity

theorem cubeOddCap_nonneg (β : ℝ) : 0 ≤ cubeOddCap β :=
  mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

theorem cubePanelCap_nonneg (β : ℝ) : 0 ≤ cubePanelCap β := by
  unfold cubePanelCap
  exact mul_nonneg (by positivity)
    (add_nonneg (by positivity) (mul_nonneg (cumulantMoveCap_nonneg 3) (cubeOddCap_nonneg β)))

theorem cubicPoint_of_parts (shape : CubicShapeStatement) (arity : CubicArityStatement)
    (sides : CubicSidesStatement) (mask : CubicMaskStatement) (odd : CubicOddStatement)
    (cut : CubicCutStatement) (cumul : CubicCumulantStatement) (weights : CubicWeightsStatement)
    (holder : CubicHolderStatement) (mixed : CubicMixedStatement) (panel : CubicPanelStatement) :
    CubicPointStatement := by
  intro β hβ s ht v r hp hv σ good allowed
  have h := shape s r hp σ good allowed
  obtain ⟨hW,hJoin⟩ := weights β hβ s r σ
  refine panel s v r hv σ good allowed h _ (cubePanelCap_nonneg β) hW ?_
    (holder s r σ h) (mixed s v r σ h)
  intro z hz hzp live common
  apply hJoin z
  intro skip
  obtain ⟨S,B,C,hFork⟩ := arity r σ z good hz hzp.ne skip
  obtain ⟨hB,hC⟩ := sides r σ h z hzp live common S B C hFork
  refine cumul s r.A _ r.card _ (mul_nonneg (cubeOddCap_nonneg β)
    (varianceMap s.D z).property.1) ?_
  intro b J hJ hOdd
  exact cut β hβ (odd β hβ) s ht r σ h z S B C hFork b J hJ
    (mask _ _ hB b J hJ hOdd) (mask _ _ hC b J hJ hOdd)

theorem cubicTerm_of_parts (tapes : CubicTapesStatement) (point : CubicPointStatement)
    (pairs : CubicPairStatement) (envelope : CubicEnvelopeStatement)
    (integrate : CubicIntegralStatement) (average : CubicPoolStatement) :
    CubicTermStatement := by
  intro β hβ
  obtain ⟨C,hC,hPool⟩ := average β hβ
  refine ⟨C,hC,?_⟩
  intro s ht v B hBudget p hp hv
  have hp₀ : 0 ≤ cubeThird s p := integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _
  refine hPool s ht p hp _ (add_nonneg hBudget.pos hp₀) ?_
  intro r he
  subst p
  obtain ⟨nodup,old,size,ae⟩ := tapes s r hp
  obtain ⟨reg,pos,price⟩ := envelope s v B hBudget r.p r.list nodup old size hv
    (pairs s v B hBudget r.p r.list nodup old)
  exact integrate s r _ _ _ (cubePanelCap_nonneg β) reg pos price ae (point β hβ s ht v r hp hv)

theorem cubic_of_leaves (expand : ExpandStatement) (errors : JointErrorsStatement)
    (width : CubicWidthStatement) (low : CubicLowStatement) (moments : CubicMomentsStatement)
    (tapes : CubicTapesStatement) (shape : CubicShapeStatement) (arity : CubicArityStatement)
    (sides : CubicSidesStatement) (mask : CubicMaskStatement) (odd : CubicOddStatement)
    (cut : CubicCutStatement) (cumul : CubicCumulantStatement) (weights : CubicWeightsStatement)
    (holder : CubicHolderStatement) (mixed : CubicMixedStatement) (panel : CubicPanelStatement)
    (pairs : CubicPairStatement) (envelope : CubicEnvelopeStatement)
    (integrate : CubicIntegralStatement) (average : CubicPoolStatement)
    (taylor : CubicTaylorStatement) (restore : CubicRestorationStatement)
    (meas : CubicMeasStatement) (charge : CubicChargeStatement) (scale : CubicScaleStatement) :
    CubicStatement := by
  have point := cubicPoint_of_parts shape arity sides mask odd cut cumul weights holder mixed panel
  have term := cubicTerm_of_parts tapes point pairs envelope integrate average
  intro β hβ R far hR _
  have hβ₀ := zero_lt_one.trans hβ
  have hR₀ := zero_lt_one.trans_le hR
  obtain ⟨c,hc,h₃⟩ := closedMomentInputs.cube β R hβ₀ hR
  obtain ⟨d,hd,h₄⟩ := closedMomentInputs.fourth β R R hβ₀ hR hR₀
  obtain ⟨C,hC,hTerm⟩ := term β hβ
  obtain ⟨E,hE,hRest⟩ := restore errors.1 β hβ
  obtain ⟨k,hk,hScale⟩ := scale β R hβ hR c d C E hc hd hC hE
  refine ⟨k,hk,Eventually.of_forall fun _ x _ => ?_⟩
  obtain ⟨bands,tail⟩ := h₃ x.s.D x.temp x.Δ x.cmp .overlap
  have hL : 1 ≤ logSize x.s.D.N := le_add_of_nonneg_right
    (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) x.s.D.N]))
  have size := x.square.trans (le_mul_of_one_le_right hR₀.le
    (Real.one_le_rpow hL hR₀.le))
  have fourth := h₄ x.s.D x.temp x.Δ x.cmp size .overlap
  have single := low β R far hβ hR x (width β R far hβ hR x) c hc tail
  have budget := moments β R far hβ hR x c d hc hd single bands fourth
  obtain ⟨m₃,m₄⟩ := meas expand x.s
  have hRest' (p : Level) (hp : prescribedOriginal x.s.D p) :
      |x.s.rest p| ≤ E*(cubeBudgetAt x.s R c d + cubeFourth x.s p) := by
    obtain ⟨hi,h⟩ := taylor x.s p hp
    exact h.trans (hRest x.s x.temp _ budget.inv budget.fourth hi p hp)
  have paid := charge β R far x _ C E budget hC hE m₃ m₄
    (hTerm x.s x.temp _ _ budget) hRest'
  exact ⟨paid.1,paid.2.trans (hScale x.s x.temp)⟩

end
end SKSharp.EL
