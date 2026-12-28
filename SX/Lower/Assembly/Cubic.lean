module
public import SX.Lower.Statements.Cubic
public import SX.Lower.Assembly.Start

@[expose] public section
open MeasureTheory Filter Set SKUpper
open scoped Classical
namespace SKSharp.Low
noncomputable section
open Sides

theorem cubicScan_of_parts (norm : NormalizeStatement)
    (stamp : CubicStampStatement) (clip : CubicClipStatement) (gate : CubicGateStatement)
    (pull : CubicPullStatement) (count : CubicCountStatement) (coef : CubicCoefficientStatement)
    (panel : CubicPanelStatement) (rate : CubicRateStatement) (sum : CubicSumStatement) :
    CubicScanStatement := by
  intro P B D
  obtain ⟨M,hm⟩ := clip norm P D
  obtain ⟨K,hk⟩ := count P D
  obtain ⟨V,hv⟩ := coef norm P D
  obtain ⟨C,hc⟩ := rate P B D K V
  obtain ⟨N,hn⟩ := sum norm P D M K C
  refine ⟨N,?_⟩
  intro X H hx Z _ μ f j Y
  apply hn X Z μ f j Y
  intro A ha
  obtain ⟨S⟩ := stamp P X Z μ f j D Y A ha
  obtain ⟨hl,hamp,hs⟩ := hk X Z μ f j Y A ha S
  refine ⟨S,hl,?_,hm X Z μ f j Y A ha,pull norm gate P X H B hx Z μ f j D Y A ha S⟩
  intro R hr hf
  have hnn : 0 ≤ Y.e := S.motion.nonneg
  have hp := panel norm P X H B hx Z μ f j D Y A ha S R hr hf (hs R hr)
    (price j K) (price j V * Y.e) hamp (mul_nonneg (price_pos j V).le hnn)
    (hv X Z μ f j Y A ha S R hr)
  exact ⟨hp.1, hp.2.trans (hc X H hx j Y.e hnn Y.cost)⟩

theorem fresh_of_scans (h : Inputs) (sq : SquareStatement) (reg : FreshRegularStatement)
    (bud : CubicBudgetStatement) (rows : CubicRowStatement) (cells : CubicSquareStatement)
    (scan : CubicScanStatement) : FreshDeltaStatement ∧ FreshSquareStatement := by
  constructor
  · intro P
    obtain ⟨G,hg⟩ := h.geo P
    obtain ⟨M,hm⟩ := h.moments P
    obtain ⟨B,hb⟩ := bud h.geo P
    obtain ⟨D,hd⟩ := rows h.shared.norm reg P M G
    obtain ⟨C,hc⟩ := scan P B D
    refine ⟨C, Along.mono (hg.and ((h.charts P).and (hm.and hb))) ?_⟩
    rintro X ⟨hG,hX,hM,H,hH⟩ s hs
    obtain ⟨Y⟩ := hd X hG hX hM (sq P X hG.tiling) s hs
    exact hc X H hH ℝ X.χ _ s.length Y
  · intro P
    obtain ⟨G,hg⟩ := h.geo P
    obtain ⟨B,hb⟩ := bud h.geo P
    obtain ⟨D,hd⟩ := cells h.shared.norm reg P G
    obtain ⟨C,hc⟩ := scan P B D
    refine ⟨C, Along.mono (hg.and ((h.charts P).and hb)) ?_⟩
    rintro X ⟨hG,hX,H,hH⟩
    obtain ⟨Y⟩ := hd X hG hX (sq P X hG.tiling)
    simpa only [price,zero_add,one_pow,mul_one] using hc X H hH (ℝ × ℝ) X.square _ 0 Y

theorem fresh_of_parts (h : Inputs) (sq : SquareStatement) (reg : FreshRegularStatement)
    (bud : CubicBudgetStatement) (rows : CubicRowStatement) (cells : CubicSquareStatement)
    (stamp : CubicStampStatement) (clip : CubicClipStatement) (gate : CubicGateStatement)
    (pull : CubicPullStatement) (count : CubicCountStatement) (coef : CubicCoefficientStatement)
    (panel : CubicPanelStatement) (rate : CubicRateStatement) (sum : CubicSumStatement) :
    FreshDeltaStatement ∧ FreshSquareStatement :=
  fresh_of_scans h sq reg bud rows cells
    (cubicScan_of_parts h.shared.norm stamp clip gate pull count coef panel rate sum)

end
end SKSharp.Low
