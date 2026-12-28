module
public import SX.Long.Statements.SpineReadout

@[expose] public section

open Filter MeasureTheory Set SKUpper

namespace SKSharp.Long
noncomputable section
open Spine UpperFlank

private theorem raw_readout (d : Row) (z : LongList)
    (a : Y d z = 0 ∧ X d z = clippedCovarianceAt d.D d.H z.1 z.2)
    (b : d.term 0 z = imageGamma d.D (varianceMap d.D z.1) * Y d z ∧
      d.term 2 z = blend d.D * imageMultiplier d.D (varianceMap d.D z.1) *
        (X d z - expectedSelfOverlap d.D z.1 * Y d z)) :
    multiplierGap d.D z.1 * clippedCovarianceAt d.D d.H z.1 z.2 =
      d.term 1 z + d.term 3 z + d.term 4 z + d.term 5 z +
        (d.term 6 z + d.term 7 z + d.rem z) + d.corr z := by
  have e : d.rem z = X d z - ∑ i, d.term i z := rfl
  rw [e, Fin.sum_univ_eight, b.1, b.2, a.1, a.2, Row.corr, oneSpinGap]
  ring

theorem readout_of_spine (h : SpineReadoutLeavesStatement) : ReadoutStatement := by
  obtain ⟨laws,named,trace,corr⟩ := h
  intro nrm exp _ err _ _ β hβ K R _
  have hβ' : 1 ≤ 8*β^2 := by nlinarith
  refine ⟨8*β^2,0,hβ',le_rfl,.of_forall ?_⟩
  intro n d db _ _ _ t ht
  have g := laws nrm d
  obtain ⟨hi,hc,hb⟩ := corr nrm d g
  refine ⟨hi,?_,hc,hb.trans ?_⟩
  · have first : ∀ᵐ z ∂d.π, Good d z := (g.bounds false).2.2.2.2.2
    have second : ∀ᵐ z ∂d.π.map diag, Good d z := (g.bounds true).2.2.2.2.2
    have hm : Measurable diag := measurable_snd.prodMk measurable_snd
    filter_upwards [first, ae_of_ae_map hm.aemeasurable second] with z hz hz'
    have e w hw := raw_readout d w (named exp err d g w hw) (trace nrm exp d g w hw)
    change multiplierGap d.D (diag z).1 *
        clippedCovarianceAt d.D d.H (diag z).1 (diag z).2 -
      multiplierGap d.D z.1 * clippedCovarianceAt d.D d.H z.1 z.2 = _
    rw [e (diag z) hz',e z hz]
    unfold Row.linear Row.quadratic Row.remaining Row.mixed Row.both Row.tail diff
    ring
  · exact mul_le_mul_of_nonneg_right (by simpa only [db,Real.rpow_zero,mul_one] using ht)
      ((div_nonneg g.pos.1.le g.pos.2.2.2.1.le).trans g.rest)

end
end SKSharp.Long
