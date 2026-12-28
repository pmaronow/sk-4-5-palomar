module
public import UWindowTail

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def longWindowCutoff (C A v k : ℝ) : ℝ := min v (A^(-(13/25:ℝ)))/(100*C*k^2)

theorem longWindowCutoff_pos {C A v k : ℝ} (hC : 0 < C) (hA : 0 < A) (hv : 0 < v) (hk : 0 < k) :
    0 < longWindowCutoff C A v k :=
  div_pos (lt_min hv (Real.rpow_pos_of_pos hA _)) (by positivity)

theorem longWindowCutoff_bounds {C A v k : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A) (hv : 0 ≤ v)
    (hv' : v ≤ 1) (hk : 1 ≤ k) :
    let η := longWindowCutoff C A v k
    cutoff C A v k ≤ η ∧ η ≤ v/(100*C*k) ∧ η ≤ A^(-(13/25:ℝ))/100 ∧ η ≤ v := by
  intro η
  let l := A^(-(13/25:ℝ))
  have hA₀ := zero_lt_one.trans_le hA
  have hk₀ := zero_lt_one.trans_le hk
  have hC₀ := zero_lt_one.trans_le hC
  have hl : 0 ≤ l := Real.rpow_nonneg hA₀.le _
  have hl₁ : l ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hA (by norm_num)
  have hDen : 0 < 100*C*k^2 := by positivity
  have hWide : cutoff C A v k ≤ η := by
    have he : cutoff C A v k = (v*l)/(100*C*k^2) := by
      unfold cutoff l
      rw [Real.rpow_neg hA₀.le]
      field_simp [(Real.rpow_pos_of_pos hA₀ (13/25:ℝ)).ne']
    rw [he]
    exact div_le_div_of_nonneg_right (le_min (mul_le_of_le_one_right hv hl₁)
      (mul_le_of_le_one_left hl hv')) hDen.le
  have hk₂ : k ≤ k^2 := by rw [pow_two]; exact le_mul_of_one_le_left hk₀.le hk
  have hm : η ≤ v/(100*C*k) := by
    refine (div_le_div_of_nonneg_right (min_le_left v l) hDen.le).trans ?_
    exact div_le_div_of_nonneg_left hv (by positivity) (mul_le_mul_of_nonneg_left hk₂ (by positivity))
  have hlm : η ≤ l/100 := by
    refine (div_le_div_of_nonneg_right (min_le_right v l) hDen.le).trans ?_
    exact div_le_div_of_nonneg_left hl (by norm_num)
      ((le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 100) hC).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hk)))
  refine ⟨hWide,hm,hlm,hm.trans (div_le_self hv ?_)⟩
  have h := one_le_mul_of_one_le_of_one_le hC hk
  nlinarith only [h]

theorem longCutoff_near {D : Trial} {a b : Level} {C A v k Δ top : ℝ}
    (hab : a ≤ b) (hC : 1 ≤ C) (hA : 1 ≤ A) (hv : 0 < v) (hv' : v ≤ 1) (hk : 1 ≤ k)
    (hW : (b:ℝ)-a ≤ longWindowCutoff C A v k) (hΔ : Δ ≤ longWindowCutoff C A v k)
    (hTop : (b:ℝ)+A^(-(13/25:ℝ)) ≤ top)
    (hInc : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y+2*Δ ≤ top →
      cdf D y-cdf D x ≤ C*(y-x+Δ)) :
    (D.profile.val : Measure Level).real (Energy.nearSupport (longWindowCutoff C A v k) a b) ≤ v/(20*k) := by
  let e := longWindowCutoff C A v k
  have he : 0 < e := longWindowCutoff_pos (zero_lt_one.trans_le hC) (zero_lt_one.trans_le hA) hv
    (zero_lt_one.trans_le hk)
  obtain ⟨_,hCut₁,hCut₂,_⟩ := longWindowCutoff_bounds hC hA hv.le hv' hk
  have hP := Real.rpow_nonneg (zero_le_one.trans hA) (-(13/25:ℝ))
  have hb : (b:ℝ)+e+2*Δ ≤ top := by linarith only [hTop,hP,hCut₂,hΔ]
  have h := profile_near_mass D hab he.le (hInc _ _ a.prop.1
    ((show (a:ℝ) ≤ b from hab).trans (le_add_of_nonneg_right he.le)) hb)
  have hCoef : C*((b:ℝ)+e-(a:ℝ)+Δ) ≤ C*(3*e) :=
    mul_le_mul_of_nonneg_left (by linarith only [hW,hΔ]) (zero_le_one.trans hC)
  refine h.trans (hCoef.trans ?_)
  calc
    _ ≤ C*(3*(v/(100*C*k))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hCut₁ (by norm_num)) (zero_le_one.trans hC)
    _ = (3/100:ℝ)*(v/k) := by field_simp
    _ ≤ v/(20*k) := by
      have h : 0 ≤ v/k := div_nonneg hv.le (zero_le_one.trans hk)
      rw [show v/(20*k) = (1/20:ℝ)*(v/k) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) h

end
end SKSharp.UpperFlank
