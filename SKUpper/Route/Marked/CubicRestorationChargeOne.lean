module
public import SKUpper.Route.Marked.CubicRestorationMoment
public import SKUpper.Route.Marked.CubicRestorationLeaf
import all SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main
import Batteries.Tactic.OpenPrivate

@[expose] public section
noncomputable section
open MeasureTheory Set Filter FourPapersCommon QuantitativeFollowup
namespace SKUpper.Route.MarkedHeat.CubicRestoration

open private ChargedHistory AllowedLevel AllowedLevel.mono
  fourthCharge fourthCharge_continuous rankCharge rankPay rankCharge_nonneg rankPay_nonneg
  rankCharge_measurable rankCharge_ae ae_charged_address abs_rankedSource_budget
  oldPair_charged oldFresh_charged separate_charged same_charged branch_charged independent_charged
  from SKUpper.W.K_III_3_2_mixed_native_cells_c1a3181c7a49.Main

set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

private theorem abs_splitEvaluation_budget {D : Trial} (X : SplitRawTreeTest D)
    {A : AddressedSource D X.history} (hA : CanonicalAppendGeometry A)
    (hρ : 0 < D.ρ) (htop : freeMeasure D {1} = 0)
    {W C : ℝ} (hW : 0 ≤ W) (hC : 0 ≤ C) (hH : ChargedHistory D W X.history)
    (hpos : 0 < X.arity) (hk : X.arity ≤ 16)
    (color : Fin 2) (receive : List (SplitRawTreeTest D) → ℝ)
    (hins : ∀ (B : AddressedAppend X.history) (V : ℝ), W ≤ V →
      ChargedHistory D V B.after →
      |receive [X.insert B color false]| ≤ C * (V + ∫ w, rankCharge D w ∂freeRanks D.s))
    (hind : ∀ (J : HistoryTree 2) (V : ℝ), W ≤ V → ChargedHistory D V J →
      |receive [X, splitIndependentRawTest D J color false]| ≤
        C * (V + ∫ w, rankCharge D w ∂freeRanks D.s)) :
    |splitEvaluationFor X A color false receive| ≤
      10000 * C * (W + ∫ w, rankCharge D w ∂freeRanks D.s) := by
  let T := X.history.skeleton
  let g := rankCharge D
  let U := ∫ w, g w ∂freeRanks D.s
  let a := rankPay (v := X.history.vertices) g
  let _ : IsFiniteMeasure (freeMeasure D) := parisiFreeMeasure_finite D.profile.val D.s
  have hi : Integrable (fourthCharge D) (freeMeasure D) :=
    (integrable_overlapMoment D hρ 4).add (integrable_const _)
  have hgi : Integrable g (freeRanks D.s) := by
    have hm : Measurable (freeQuantile D) := parisiFreeQuantile_measurable D.profile.val D.s
    have hmap : (freeRanks D.s).map (freeQuantile D) = freeMeasure D :=
      parisiFreeQuantile_printed_open_map D.profile.val D.s
    have h := (integrable_map_measure (fourthCharge_continuous D hρ).measurable.aestronglyMeasurable
      hm.aemeasurable).mp (hmap.symm ▸ hi)
    exact h
  have ha₀ (b : AddressChoice X.history.vertices) : 0 ≤ a b := rankPay_nonneg b
  have hU : 0 ≤ U := integral_nonneg (rankCharge_nonneg D)
  have ha := ae_charged_address hρ htop hW hH
  have hf := rankCharge_ae D htop
  unfold splitEvaluationFor
  apply abs_rankedSource_budget T hpos hk _ g (rankCharge_measurable D hρ) hgi
    (rankCharge_nonneg D) W C hW hC <;> dsimp only
  · intro i j
    split_ifs with he
    · exact hins _ W le_rfl (oldPair_charged hH hA i j he)
    · simpa only [abs_zero] using mul_nonneg hC (add_nonneg hW hU)
  · intro i
    filter_upwards [ha] with b hb
    have hV : W ≤ W + a b := le_add_of_nonneg_right (ha₀ b)
    exact (hins _ _ hV (oldFresh_charged hH hV hA i b hb.1 hb.2)).trans_eq (by ring)
  · filter_upwards [ha] with b hb
    filter_upwards [ha] with c hc
    have hV : W ≤ W + a b + a c :=
      (le_add_of_nonneg_right (ha₀ b)).trans (le_add_of_nonneg_right (ha₀ c))
    have hb' := hb.2.mono (le_add_of_nonneg_right (ha₀ c))
    have hc' := hc.2.mono (by linarith only [ha₀ b] : W + a c ≤ W + a b + a c)
    exact (hins _ _ hV (separate_charged hH hV hA b c hb.1 hc.1 hb' hc')).trans_eq (by ring)
  · filter_upwards [ha] with b hb
    have hV : W ≤ W + a b := le_add_of_nonneg_right (ha₀ b)
    exact (hins _ _ hV (same_charged hH hV hA b hb.1 hb.2)).trans_eq (by ring)
  · filter_upwards [ha] with b hb
    let s := {w : ℝ | (choiceAddress D T b).2 < freeQuantile D w}
    have hs : MeasurableSet s := measurableSet_lt measurable_const
      (parisiFreeQuantile_measurable D.profile.val D.s)
    filter_upwards [ae_restrict_of_ae (s := s) hf,
      ae_restrict_mem (μ := freeRanks D.s) hs] with w hw hws
    have hV : W ≤ W + a b + g w :=
      (le_add_of_nonneg_right (ha₀ b)).trans (le_add_of_nonneg_right (rankCharge_nonneg D w))
    have hb' := hb.2.mono (le_add_of_nonneg_right (rankCharge_nonneg D w))
    have hw' : AllowedLevel D (W + a b + g w) (freeQuantile D w) :=
      ⟨hw.2.1, hw.2.2, le_add_of_nonneg_left (add_nonneg hW (ha₀ b))⟩
    exact (hins _ _ hV (branch_charged hH hV hA b w hb.1 hw.1 hws hb' hw')).trans_eq (by ring)
  · filter_upwards [hf] with w hw
    have hV : W ≤ W + g w := le_add_of_nonneg_right (rankCharge_nonneg D w)
    have hw' : AllowedLevel D (W + g w) (freeQuantile D w) :=
      ⟨hw.2.1, hw.2.2, le_add_of_nonneg_left hW⟩
    exact (hind _ _ hV (independent_charged hA hw.1 hw')).trans_eq (by ring)

end SKUpper.Route.MarkedHeat.CubicRestoration
