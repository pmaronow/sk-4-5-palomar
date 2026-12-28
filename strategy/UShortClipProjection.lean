module
public import UShortClip

@[expose] public section

open MeasureTheory Set QuantitativePaper SKUpper

namespace SKSharp.UpperFlank
noncomputable section
open SKUpper.W.K_III_8V3_recovery_1_6cee32297b2c

private theorem clip_contract (H x y : ℝ) : |SKUpper.clip H x-SKUpper.clip H y| ≤ |x-y| := by
  have h : LipschitzWith 1 (SKUpper.clip H) := (LipschitzWith.id.const_min H).const_max (-H)
  simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using h.dist_le_mul x y

private theorem clip_error_square {H : ℝ} (hH : 0 ≤ H) (x : ℝ) :
    (SKUpper.clip H x-x)^2 ≤ if H/2 < |x| then x^2 else 0 := by
  by_cases hLow : x < -H
  · have hx : x ≤ 0 := by linarith only [hLow,hH]
    have hz : H/2 < |x| := by rw [abs_of_nonpos hx]; linarith only [hLow,hH]
    rw [ite_eq_left hz,SKUpper.clip,min_eq_right (by linarith only [hx,hH]),max_eq_left hLow.le]
    rw [← sq_abs (-H-x),← sq_abs x]
    apply pow_le_pow_left₀ (a:=|-H-x|) (abs_nonneg _) _ 2
    rw [abs_of_nonneg (sub_nonneg.mpr hLow.le),abs_of_nonpos hx]
    linarith only [hH]
  · by_cases hHigh : H < x
    · have hx : 0 ≤ x := hH.trans hHigh.le
      have hz : H/2 < |x| := by rw [abs_of_nonneg hx]; linarith only [hHigh,hH]
      rw [ite_eq_left hz,SKUpper.clip,min_eq_left hHigh.le,max_eq_right (by linarith only [hH]),
        ← sq_abs (H-x),← sq_abs x]
      apply pow_le_pow_left₀ (a:=|H-x|) (abs_nonneg _) _ 2
      rw [abs_of_nonpos (sub_nonpos.mpr hHigh.le),abs_of_nonneg hx]
      linarith only [hH]
    · rw [SKUpper.clip,min_eq_right (le_of_not_gt hHigh),max_eq_right (le_of_not_gt hLow),sub_self]
      split_ifs
      · simpa only [zero_pow (by decide : (2:ℕ) ≠ 0)] using sq_nonneg x
      · norm_num

private theorem square_of_average_le {ι : Type*} [Fintype ι] (w x : ι → ℝ)
    (hW : ∀ i, 0 ≤ w i) (hSum : ∑ i,w i = 1) : (∑ i,w i*x i)^2 ≤ ∑ i,w i*(x i)^2 := by
  let z := ∑ i,w i*x i
  have h₀ : 0 ≤ ∑ i,w i*(x i-z)^2 := Finset.sum_nonneg fun i _ => mul_nonneg (hW i) (sq_nonneg _)
  have hEq : (∑ i,w i*(x i-z)^2) = (∑ i,w i*(x i)^2)-z^2 := by
    have h (i : ι) : w i*(x i-z)^2 = w i*(x i)^2-(2*z)*(w i*x i)+(z^2)*(w i) := by ring
    simp_rw [h,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,hSum,mul_one]
    change (∑ i,w i*(x i)^2)-2*z*z+z^2 = _
    ring
  exact sub_nonneg.mp (hEq ▸ h₀)

private theorem clipped_projection_pointwise (D : Trial) {H : ℝ} (hH : 0 ≤ H) (q : Level) (z : Sample D) :
    (pairClipAt D H q z-centeredSelf D q z)^2 ≤
      2*(∑ σ, ∑ τ, jointSpinWeight D q z σ*jointSpinWeight D q z τ*
        (overlap D.N σ τ-selfOverlap D q z)^2) +
      2*(if H/2 < |centeredSelf D q z| then centeredSelf D q z^2 else 0) := by
  let w (p : Configuration D.N × Configuration D.N) := jointSpinWeight D q z p.1*jointSpinWeight D q z p.2
  let x (p : Configuration D.N × Configuration D.N) := overlap D.N p.1 p.2-expectedSelfOverlap D q
  let y := centeredSelf D q z
  let C := SKUpper.clip H y
  have hw (p : Configuration D.N × Configuration D.N) : 0 ≤ w p :=
    mul_nonneg (w_nonneg D q z p.1) (w_nonneg D q z p.2)
  have hW : ∑ p,w p = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [w,← Finset.mul_sum,w_sum D q z,mul_one]
  have hA : pairClipAt D H q z-C = ∑ p,w p*(SKUpper.clip H (x p)-C) := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hW,one_mul]
    rw [Fintype.sum_prod_type]
    rfl
  have hB : (pairClipAt D H q z-C)^2 ≤ ∑ p,w p*(x p-y)^2 := by
    rw [hA]
    refine (square_of_average_le w _ hw hW).trans (Finset.sum_le_sum fun p _ => ?_)
    apply mul_le_mul_of_nonneg_left _ (hw p)
    have h := clip_contract H (x p) y
    rw [← sq_abs (SKUpper.clip H (x p)-C),← sq_abs (x p-y)]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  have hE : (∑ p,w p*(x p-y)^2) = ∑ σ, ∑ τ, jointSpinWeight D q z σ*jointSpinWeight D q z τ*
      (overlap D.N σ τ-selfOverlap D q z)^2 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro σ _
    apply Finset.sum_congr rfl
    intro τ _
    unfold w x y centeredSelf
    ring
  have hT := clip_error_square hH y
  rw [hE] at hB
  change (pairClipAt D H q z-y)^2 ≤ _
  nlinarith only [hB,hT,sq_nonneg ((pairClipAt D H q z-C)-(C-y))]

set_option maxHeartbeats 1000000 in
theorem clip_projection_square (D : Trial) (hρ : 0 < D.ρ) {H : ℝ} (hH : 0 ≤ H) (q : Level) :
    (∫ z, (pairClipAt D H q z-centeredSelf D q z)^2 ∂physicalLaw D) ≤
      2*physicalThermalSquare D q+2*clipTailAt D H q := by
  let F (z : Sample D) := (pairClipAt D H q z-centeredSelf D q z)^2
  let U (z : Sample D) := if H/2 < |centeredSelf D q z| then centeredSelf D q z^2 else 0
  let T (z : Sample D) := ∑ σ, ∑ τ, jointSpinWeight D q z σ*jointSpinWeight D q z τ*
      (overlap D.N σ τ-selfOverlap D q z)^2
  have hF : Integrable F (physicalLaw D) := by
    refine intP D (((mfix (pairClipAt_joint D hρ H) q).sub (mcq D q)).pow_const 2) ((H+1)^2) ?_
    intro z
    unfold F
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
      (add_le_add (pairClipAt_abs_le D hH q z) (c_abs D q z))) _
  have hU : Integrable U (physicalLaw D) := by
    refine intP D (Measurable.ite (measurableSet_lt measurable_const (mcq D q).abs)
      ((mcq D q).pow_const 2) measurable_const) 1 ?_
    intro z
    unfold U
    split_ifs
    · rw [abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (c_abs D q z)
    · simp
  have hT : Integrable T (physicalLaw D) := intP D (mfix (mG D jointSpinVersion hρ) q) 4
    (fun z => abs_wsum_le _ (w_nonneg D q z) (w_sum D q z) _ _ (ov_S_sq D q z))
  rw [thermal_eq]
  change (∫ z, F z ∂physicalLaw D) ≤ 2*(∫ z, T z ∂physicalLaw D)+2*(∫ z, U z ∂physicalLaw D)
  rw [← integral_const_mul,← integral_const_mul,← integral_add (hT.const_mul 2) (hU.const_mul 2)]
  exact integral_mono hF ((hT.const_mul 2).add (hU.const_mul 2)) (clipped_projection_pointwise D hH q)

end
end SKSharp.UpperFlank
