module
public import SX.EarlyLong.Statements.Geometry

namespace SKSharp.EarlyLong.Proofs

open Filter MeasureTheory Set SKUpper

noncomputable section

private theorem budget_nonneg (N : ℕ) (A : ℝ) (hA : 0 ≤ A) :
    0 ≤ pressureBudget N * A ^ (-(1/100:ℝ)) := by
  apply mul_nonneg _ (Real.rpow_nonneg hA _)
  unfold pressureBudget endpointWidth
  positivity

public theorem Generation : SKSharp.EL.GenerationStatement := by
  intro β K x R hp hL hs
  obtain ⟨hmeas, hpt⟩ := hs
  unfold SKSharp.EL.Row.Geometry
  intro j hj hG hcone
  have h0 : 0 ≤ hardStart x.O.N := by
    unfold hardStart
    positivity
  have hA : 0 ≤ x.A := div_nonneg (h0.trans x.start) h0
  have hsrc : SKSharp.LongSource K x.D x.node.2.1 x.i x.survivor x.keep (3*x.C) x.W :=
    Or.inl ⟨x.O, x.μ, x.top, x.C, x.U, rfl, x.ord, x.pen, x.span, rfl, rfl, rfl, rfl⟩
  refine
    { time := ⟨x.start, hp.stable, x.stop⟩
      floor_eq := x.node.2.2.2
      clock := x.site.clock
      mass := x.site.transport
      scales := ⟨hL, x.high, x.last⟩
      comparison := hp.comparison
      band := le_trans Measure.restrict_le_self hp.dom
      generation :=
        ⟨x.keep, 3*x.C, x.W, x.Cv, j, hsrc, by linarith [x.c_ge], hp.widths, x.cv_pos, hj,
          ae_restrict_mem hmeas, hpt, rfl, hG⟩
      cone := le_trans hcone (mul_le_mul_of_nonneg_right hp.cover (budget_nonneg x.D.N x.A hA)) }

end

end SKSharp.EarlyLong.Proofs
