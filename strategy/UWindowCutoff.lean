module
public import UWindowScale
public import EnergySharpTail

@[expose] public section

open MeasureTheory Set SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def cutoff (C A v k : ℝ) : ℝ := v/(100*C*k^2*A^(13/25:ℝ))

theorem cutoff_pos {C A v k : ℝ} (hC : 0 < C) (hA : 0 < A) (hv : 0 < v) (hk : 0 < k) :
    0 < cutoff C A v k := by
  unfold cutoff
  have := Real.rpow_pos_of_pos hA (13/25:ℝ)
  positivity

theorem cutoff_bounds {C A v k : ℝ} (hC : 1 ≤ C) (hA : 1 ≤ A)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hk : 1 ≤ k) :
    cutoff C A v k ≤ v/(100*C*k) ∧
      cutoff C A v k ≤ A^(-(13/25:ℝ))/100 ∧ cutoff C A v k ≤ v := by
  have hC₀ := zero_lt_one.trans_le hC
  have hA₀ := zero_lt_one.trans_le hA
  have hk₀ := zero_lt_one.trans_le hk
  have hP : 1 ≤ A^(13/25:ℝ) := Real.one_le_rpow hA (by norm_num)
  have hQ : k ≤ k^2 := by nlinarith only [mul_le_mul_of_nonneg_left hk hk₀.le]
  have h : cutoff C A v k ≤ v/(100*C*k) := by
    apply div_le_div_of_nonneg_left hv (by positivity)
    calc
      _ ≤ 100*C*k^2 := mul_le_mul_of_nonneg_left hQ (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hP
  have h' : cutoff C A v k ≤ A^(-(13/25:ℝ))/100 := by
    rw [Real.rpow_neg hA₀.le]
    calc
      _ ≤ 1/(100*A^(13/25:ℝ)) := by
        unfold cutoff
        have h := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (n:=2) hk)
        refine div_le_div₀ (by norm_num) hv' (by positivity) ?_
        have hp : A^(13/25:ℝ) ≤ (C*k^2)*A^(13/25:ℝ) :=
          le_mul_of_one_le_left (Real.rpow_nonneg hA₀.le _) h
        exact (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ) ≤ 100)).trans_eq (by ring)
      _ = _ := by ring
  refine ⟨h,h',h.trans (div_le_self hv ?_)⟩
  have h := one_le_mul_of_one_le_of_one_le hC hk
  nlinarith only [h]

theorem profile_near_mass (D : Trial) {a b : Level} {η Δ C : ℝ}
    (hab : a ≤ b) (hη : 0 ≤ η)
    (hInc : cdf D ((b:ℝ)+η) - cdf D a ≤ C*((b:ℝ)+η-(a:ℝ)+Δ)) :
    (D.profile.val : Measure Level).real (Energy.nearSupport η a b) ≤
      C*((b:ℝ)+η-(a:ℝ)+Δ) := by
  let X := {z : Level | (z:ℝ) ≤ a}
  let Y := {z : Level | (z:ℝ) ≤ (b:ℝ)+η}
  have hX : MeasurableSet X := measurable_subtype_coe measurableSet_Iic
  have hXY : X ⊆ Y := fun _ hz => (hz.trans (show (a:ℝ) ≤ b from hab)).trans
    (le_add_of_nonneg_right hη)
  have hsub : Energy.nearSupport η a b ⊆ Y\X :=
    fun _ hz => ⟨hz.2.le,not_le.mpr hz.1⟩
  exact (measureReal_mono hsub).trans ((measureReal_sdiff hXY hX).le.trans hInc)

theorem cutoff_near {D : Trial} {a b : Level} {C A v k Δ top : ℝ}
    (hab : a ≤ b) (hC : 1 ≤ C) (hA : 1 ≤ A) (hv : 0 < v) (hv' : v ≤ 1) (hk : 1 ≤ k)
    (hW : (b:ℝ)-a ≤ cutoff C A v k) (hΔ : Δ ≤ cutoff C A v k)
    (hTop : (b:ℝ)+A^(-(13/25:ℝ)) ≤ top)
    (hInc : ∀ x y : ℝ, 0 ≤ x → x ≤ y → y+2*Δ ≤ top →
      cdf D y-cdf D x ≤ C*(y-x+Δ)) :
    (D.profile.val : Measure Level).real (Energy.nearSupport (cutoff C A v k) a b) ≤ v/(20*k) := by
  let e := cutoff C A v k
  have he : 0 < e := cutoff_pos (zero_lt_one.trans_le hC) (zero_lt_one.trans_le hA) hv
    (zero_lt_one.trans_le hk)
  have hh := cutoff_bounds hC hA hv.le hv' hk
  have hP := Real.rpow_nonneg (zero_le_one.trans hA) (-(13/25:ℝ))
  have hb : (b:ℝ)+e+2*Δ ≤ top := by linarith only [hTop,hP,hh.2.1,hΔ]
  have h := profile_near_mass D hab he.le (hInc _ _ a.prop.1
    ((show (a:ℝ) ≤ b from hab).trans (le_add_of_nonneg_right he.le)) hb)
  have hCoef : C*((b:ℝ)+e-(a:ℝ)+Δ) ≤ C*(3*e) :=
    mul_le_mul_of_nonneg_left (by linarith only [hW,hΔ]) (zero_le_one.trans hC)
  refine h.trans (hCoef.trans ?_)
  calc
    _ ≤ C*(3*(v/(100*C*k))) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hh.1 (by norm_num)) (zero_le_one.trans hC)
    _ = (3/100:ℝ)*(v/k) := by field_simp
    _ ≤ v/(20*k) := by
      have h : 0 ≤ v/k := div_nonneg hv.le (zero_le_one.trans hk)
      rw [show v/(20*k) = (1/20:ℝ)*(v/k) by ring]
      exact mul_le_mul_of_nonneg_right (by norm_num) h

end
end SKSharp.UpperFlank
