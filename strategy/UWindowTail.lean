module
public import UWindowCutoff

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def tailConstant (top C : ℝ) : ℝ :=
  let α := 1/(1+2*C)
  max (5*max (2*C) (4/top)/Real.sqrt (α^2/8))
    (Real.sqrt (100*C*(6*C/top)^5))

theorem tailFactor_lower {A v : ℝ} (hA : 0 < A) (hv : 0 < v) :
    v⁻¹ ≤ v^2*tailFactor A v ∧ v^2*A^(13/25:ℝ) ≤ v^2*tailFactor A v := by
  have he : v^2*v^(-(3:ℝ)) = v⁻¹ := by
    rw [← Real.rpow_natCast,← Real.rpow_add hv]
    norm_num
    exact Real.rpow_neg_one _
  unfold tailFactor
  rw [mul_add,he]
  have h := Real.rpow_nonneg hA.le (13/25:ℝ)
  exact ⟨le_add_of_nonneg_right (by positivity),le_add_of_nonneg_left (by positivity)⟩

set_option maxHeartbeats 1500000 in
theorem windowTail (D : Trial) (hρ : 0 < D.ρ) {C top A v k Δ : ℝ}
    (hC : 1 ≤ C) (hTop : top ∈ Ioo (0:ℝ) 1)
    (hA : 1 ≤ A) (hv : 0 < v) (hv' : v ≤ 1) (hk : 1 ≤ k)
    (hΔ : Δ ≤ cutoff C A v k) (hΔtop : Δ ≤ top/8)
    (hGrow : ∀ x ∈ Icc (0:ℝ) 1, x ≤ C*(cdf D x+Δ))
    (hInc : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y+2*Δ ≤ top →
      cdf D y-cdf D x ≤ C*(y-x+Δ))
    (q : Level) (hq : v ≤ cdf D q) (hq' : cdf D q ≤ 2*v) :
    Energy.tailClock D (cutoff C A v k) q ≤ tailConstant top C*k*Real.sqrt (v^2*tailFactor A v) := by
  let η := cutoff C A v k
  let α := 1/(1+2*C)
  let P := tailConstant top C
  let U := v^2*tailFactor A v
  have hC₀ := zero_lt_one.trans_le hC
  have hA₀ := zero_lt_one.trans_le hA
  have hk₀ := zero_lt_one.trans_le hk
  have hη := cutoff_pos hC₀ hA₀ hv hk₀
  have hα : 0 < α := by unfold α; positivity
  have hP : 0 ≤ P := (Real.sqrt_nonneg _).trans (le_max_right _ _)
  have hU : 0 ≤ U := (inv_nonneg.mpr hv.le).trans (tailFactor_lower hA₀ hv).1
  have hΔ' := hΔ.trans (cutoff_bounds hC hA hv.le hv' hk).2.2
  by_cases hq₀ : (q:ℝ) ≤ top/2
  · have hGrowth : ∀ x ∈ Icc (q:ℝ) 1, α*(v+(x-q)) ≤ cdf D x :=
      Energy.cdf_growth_of_linear_defect D q hC₀ hΔ' hq
        (fun x hx => hGrow x ⟨q.prop.1.trans hx.1,hx.2⟩)
    have hLocal : ∀ h ∈ Icc η (top/4), cdf D ((q:ℝ)+h)-cdf D q ≤ C*(h+Δ) := by
      intro z hz
      have hz₀ : 0 ≤ z := hη.le.trans hz.1
      have hqz : (q:ℝ)+z+2*Δ ≤ top := by linarith only [hq₀,hz.2,hΔtop]
      have h := hInc _ _ q.prop.1 (le_add_of_nonneg_right hz₀) hqz
      rwa [add_sub_cancel_left] at h
    have hfar := Energy.tailClock_le_of_cdf_increment D hρ q hη (by linarith only [hTop.1])
      hΔ hC₀.le hv hα hLocal hGrowth
    have hinv : (Real.sqrt v)⁻¹ ≤ Real.sqrt U := by
      rw [← Real.sqrt_inv]
      exact Real.sqrt_le_sqrt (tailFactor_lower hA₀ hv).1
    have hCoef : 5*max (2*C) (1/(top/4))/Real.sqrt (α^2/8) ≤ P := by
      have he : 1/(top/4) = 4/top := by ring
      rw [he]
      exact le_max_left _ _
    calc
      _ ≤ 5*max (2*C) (1/(top/4))/Real.sqrt ((α^2/8)*v) := hfar
      _ = (5*max (2*C) (1/(top/4))/Real.sqrt (α^2/8))*(Real.sqrt v)⁻¹ := by
        rw [Real.sqrt_mul (by positivity)]
        ring
      _ ≤ P*Real.sqrt U := mul_le_mul hCoef hinv (by positivity) hP
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hP hk) (Real.sqrt_nonneg _)
  · have hv₀ : top/(6*C) ≤ v := by
      apply (div_le_iff₀ (by positivity : 0 < 6*C)).mpr
      have h := hGrow q q.prop
      have hCdf : cdf D q+Δ ≤ 3*v := by linarith only [hq',hΔ']
      have hQ := h.trans (mul_le_mul_of_nonneg_left hCdf hC₀.le)
      linarith only [lt_of_not_ge hq₀,hQ]
    have hinv : v⁻¹ ≤ 6*C/top := by
      have he : (top/(6*C))⁻¹ = 6*C/top := inv_div _ _
      exact (inv_anti₀ (div_pos hTop.1 (by positivity)) hv₀).trans_eq he
    have hfast := Energy.tailClock_bound D hρ hη hv q hq
    have hSq : 1/(v^2*η) ≤ (P*k*Real.sqrt U)^2 := by
      have hEq : 1/(v^2*η) = (100*C*(v⁻¹)^5)*(k^2*(v^2*A^(13/25:ℝ))) := by
        unfold η cutoff
        field_simp
      rw [hEq,mul_pow,mul_pow,Real.sq_sqrt hU]
      have hP2 : 100*C*(v⁻¹)^5 ≤ P^2 := by
        refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hv.le) hinv _) (by positivity)).trans ?_
        have hs : Real.sqrt (100*C*(6*C/top)^5)^2 = 100*C*(6*C/top)^5 :=
          Real.sq_sqrt (by positivity [hTop.1])
        rw [← hs]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_max_right _ _) _
      have hV := tailFactor_lower hA₀ hv
      calc
        _ ≤ P^2*(k^2*U) := mul_le_mul hP2
          (mul_le_mul_of_nonneg_left hV.2 (sq_nonneg k)) (by positivity) (sq_nonneg _)
        _ = _ := by ring
    exact hfast.trans (Real.sqrt_le_iff.mpr ⟨by positivity,hSq⟩)

end
end SKSharp.UpperFlank
