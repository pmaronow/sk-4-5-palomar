module
public import UEarlyCutScale
public import UWideTailScale
public import UWindowScale

@[expose] public section

open Filter SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def earlyCutDecay (A Z : ℝ) : ℝ := A^(-(1/750:ℝ))*Z^(-(1/9:ℝ))

set_option maxHeartbeats 1800000 in
theorem early_cut_relative_noise {r A β v Z d c c₀ c₁ : ℝ} (hr : 0 < r) (hA : 1 ≤ A)
    (hβ : 1 ≤ β) (hv : 0 < v) (hv₁ : v ≤ 1) (hZ : 1 ≤ Z)
    (hd₀ : (1/2:ℝ) ≤ d) (hd₁ : d ≤ 1) (hc₀ : 0 < c₀) (hc₁ : 0 < c₁)
    (hCount₀ : c₀*v/(r*A^d*Z) ≤ c) (hCount₁ : c ≤ c₁*v/(r*A^d*Z)) :
    let H := rankWidth r A
    let M := β^2*A/r^3
    let ρ := r^2*A
    ρ*((1024*c/(M*v))*Real.log (1+2*v*H^2*(M*v)/(512*c))) ≤
      9216*c₁*(Real.log (1+β^2/(256*c₀))+3)*(r^4*earlyCutDecay A Z) := by
  intro H M ρ
  let w := r*A^d*Z
  have hAp := zero_lt_one.trans_le hA
  have hZp := zero_lt_one.trans_le hZ
  have hβp := zero_lt_one.trans_le hβ
  have hw : 0 < w := by unfold w; positivity
  have hc : 0 < c := (div_pos (mul_pos hc₀ hv) hw).trans_le hCount₀
  have hM : 0 < M := by unfold M; positivity
  have hρ : 0 < ρ := by unfold ρ; positivity
  have hM' : r^(-(3:ℝ))*A ≤ M := by
    rw [Real.rpow_neg hr.le,show r^(3:ℝ)=r^3 by norm_num]
    unfold M
    have hB := mul_le_mul_of_nonneg_right (one_le_pow₀ hβ : 1 ≤ β^2) hAp.le
    rw [one_mul] at hB
    exact (show (r^3)⁻¹*A = A/r^3 by ring).le.trans
      (div_le_div_of_nonneg_right hB (by positivity))
  have hSpan := long_clock_span_price hr hAp (e := d) (show ρ = r^2*A from rfl) hM'
  have hNoise : ρ*(1024*c/(M*v)) ≤ 1024*c₁*(r^4*A^(-d)/Z) := by
    calc
      _ ≤ ρ*(1024*(c₁*v/w)/(M*v)) := by gcongr
      _ = 1024*c₁*((ρ/(M*(r*A^d)))/Z) := by unfold w; field_simp
      _ ≤ _ := by gcongr
  have hHw : H^2*M*w = β^2*A^(1+2/250+d:ℝ)*Z := by
    unfold H rankWidth M w
    rw [mul_pow,← Real.rpow_natCast (A^(1/250:ℝ)) 2,← Real.rpow_mul hAp.le]
    have hExp : A^((1/250:ℝ)*(2:ℕ))*A*A^d = A^(1+2/250+d:ℝ) := by
      conv_lhs => lhs; rhs; rw [← Real.rpow_one A]
      rw [← Real.rpow_add hAp,← Real.rpow_add hAp]
      congr 1
      norm_num
    rw [← hExp]
    field_simp
  let J := β^2/(256*c₀)
  have hJ : 0 ≤ J := by unfold J; positivity
  have hArg : 2*v*H^2*(M*v)/(512*c) ≤ J*A^(3:ℝ)*Z := by
    calc
      _ ≤ 2*v*H^2*(M*v)/(512*(c₀*v/w)) := by gcongr
      _ = (v/(256*c₀))*(H^2*M*w) := by field_simp; ring
      _ = v*(β^2/(256*c₀)*A^(1+2/250+d:ℝ)*Z) := by rw [hHw]; ring
      _ ≤ _ := by
        refine (mul_le_of_le_one_left (by positivity) hv₁).trans ?_
        change J*A^(1+2/250+d:ℝ)*Z ≤ _
        have he := Real.rpow_le_rpow_of_exponent_le hA (show 1+2/250+d ≤ (3:ℝ) by linarith only [hd₁])
        gcongr
  have hAZ : 1 ≤ A^(3:ℝ)*Z := one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hA (by norm_num)) hZ
  have hLog : Real.log (1+2*v*H^2*(M*v)/(512*c)) ≤ (Real.log (1+J)+3)*(1+Real.log A+Real.log Z) := by
    have hUp : 1+2*v*H^2*(M*v)/(512*c) ≤ (1+J)*(A^(3:ℝ)*Z) := by linarith only [hArg,hAZ]
    refine (Real.log_le_log (by positivity) hUp).trans ?_
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) hZp.ne',Real.log_rpow hAp]
    have hA' := Real.log_nonneg hA
    have hZ' := Real.log_nonneg hZ
    have hLj := Real.log_nonneg (le_add_of_nonneg_right hJ)
    nlinarith only [hA',hZ',hLj,mul_nonneg hLj hA',mul_nonneg hLj hZ']
  have hLogAZ : 1+Real.log A+Real.log Z ≤ 9*(A^(1/4:ℝ)*Z^(1/4:ℝ)) := by
    have hLA := Real.log_le_rpow_div hAp.le (by norm_num : 0 < (1/4:ℝ))
    have hLZ := Real.log_le_rpow_div hZp.le (by norm_num : 0 < (1/4:ℝ))
    have hA₁ := Real.one_le_rpow hA (by norm_num : 0 ≤ (1/4:ℝ))
    have hZ₁ := Real.one_le_rpow hZ (by norm_num : 0 ≤ (1/4:ℝ))
    nlinarith only [hLA,hLZ,hA₁,hZ₁,mul_nonneg (sub_nonneg.2 hA₁) (sub_nonneg.2 hZ₁)]
  have hDecay : (A^(-d)/Z)*(A^(1/4:ℝ)*Z^(1/4:ℝ)) ≤ earlyCutDecay A Z := by
    rw [div_eq_mul_inv,← Real.rpow_neg_one]
    calc
      _ = (A^(-d)*A^(1/4:ℝ))*(Z^(-(1:ℝ))*Z^(1/4:ℝ)) := by ring
      _ ≤ _ := by
        rw [← Real.rpow_add hAp,← Real.rpow_add hZp]
        have hA' := Real.rpow_le_rpow_of_exponent_le hA
          (show -d+1/4 ≤ -(1/750:ℝ) by linarith only [hd₀])
        have hZ' := Real.rpow_le_rpow_of_exponent_le hZ
          (by norm_num : -(1:ℝ)+1/4 ≤ -(1/9:ℝ))
        exact mul_le_mul hA' hZ' (Real.rpow_nonneg hZp.le _) (Real.rpow_nonneg hAp.le _)
  have hLog₀ : 0 ≤ Real.log (1+2*v*H^2*(M*v)/(512*c)) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  calc
    _ ≤ (1024*c₁*(r^4*A^(-d)/Z))*((Real.log (1+J)+3)*(1+Real.log A+Real.log Z)) := by
      rw [← mul_assoc]
      exact mul_le_mul hNoise hLog hLog₀ (by positivity)
    _ ≤ (1024*c₁*(r^4*A^(-d)/Z))*((Real.log (1+J)+3)*(9*(A^(1/4:ℝ)*Z^(1/4:ℝ)))) := by
      have hLj : 0 ≤ Real.log (1+J) := Real.log_nonneg (le_add_of_nonneg_right hJ)
      gcongr
    _ = 9216*c₁*(Real.log (1+J)+3)*(r^4*((A^(-d)/Z)*(A^(1/4:ℝ)*Z^(1/4:ℝ)))) := by ring
    _ ≤ _ := by
      have hLj : 0 ≤ Real.log (1+J) := Real.log_nonneg (le_add_of_nonneg_right hJ)
      gcongr

set_option maxHeartbeats 1800000 in
theorem early_cut_count_noise {β Q : ℝ} (hβ : 1 ≤ β) (hQ : 1 ≤ Q) :
    ∀ᶠ n : ℕ in atTop, ∀ A v Z : ℝ, 1 ≤ A → A ≤ (radius n)^(-(7/20:ℝ)) →
      A^(-(501/500:ℝ)) ≤ v → v ≤ 1 → 1 ≤ Z → Z ≤ Q/radius n →
      let r := radius n
      let H := rankWidth r A
      let M := β^2*A/r^3
      (r^2*A)*((1024/(M*v))*Real.log (1+2*v*H^2*(M*v)/512)) ≤
        Q^(1/9:ℝ)*(r^4*earlyCutDecay A Z) := by
  let c := 1024*(1+Real.log (1+β^2))
  have hc : 0 < c := by
    unfold c
    have hLog := Real.log_nonneg (le_add_of_nonneg_right (sq_nonneg β) : 1 ≤ 1+β^2)
    positivity
  filter_upwards [eventual_logCoef_radius hc (by norm_num : 0 ≤ (1:ℝ)),eventually_gt_atTop (0:ℕ)]
    with n hLogCoef hn
  intro A v Z hA hSpan hvA hv₁ hZ hZmax r H M
  have hr := radius_pos hn
  have hr₁ := radius_le (show 1 ≤ n by omega)
  have hAp := zero_lt_one.trans_le hA
  have hZp := zero_lt_one.trans_le hZ
  obtain ⟨hv,hHV⟩ := cappedBand_scales hr hr₁ hA hSpan hvA
  have hvp := (Real.rpow_pos_of_pos hr _).trans_le hv
  have hH : 0 < H := by unfold H rankWidth; positivity
  have hM : 0 < M := by unfold M; positivity
  have hR : 0 < r^2*A := by positivity
  have hH₁ : H ≤ 1 := hHV.trans hv₁
  have hMbound : M ≤ β^2*(n:ℝ) := by
    unfold M
    have hA' : A ≤ r^(-(2:ℝ)) := hSpan.trans
      (Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num))
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hA' (sq_nonneg β)) (by positivity)).trans_eq ?_
    rw [Real.rpow_neg hr.le,Real.rpow_two]
    calc
      _ = β^2*(r^2*r^3)⁻¹ := by change β^2*(r^2)⁻¹/r^3 = _; field_simp
      _ = _ := by
        rw [← pow_add,show (2:ℕ)+3=5 by decide]
        change β^2*((radius n)^5)⁻¹ = _
        rw [radius_five,inv_inv]
  have hArg : 1+2*v*H^2*(M*v)/512 ≤ (1+β^2)*(2+(n:ℝ)) := by
    have hH₂ : H^2 ≤ 1 := by simpa only [one_pow] using pow_le_pow_left₀ hH.le hH₁ 2
    have hB : 2*v*H^2*(M*v)/512 ≤ β^2*(n:ℝ) := by
      calc
        _ ≤ 2*1*1*((β^2*(n:ℝ))*1)/512 := by gcongr
        _ ≤ _ := by nlinarith only [mul_nonneg (sq_nonneg β) (Nat.cast_nonneg (α:=ℝ) n)]
    nlinarith only [hB,Nat.cast_nonneg (α:=ℝ) n,sq_nonneg β]
  have hLog : Real.log (1+2*v*H^2*(M*v)/512) ≤ (1+Real.log (1+β^2))*logSize n := by
    refine (Real.log_le_log (by positivity) hArg).trans ?_
    rw [Real.log_mul (by positivity) (by positivity)]
    have h₁ := upperLogSize_ge_one n
    have h₀ := Real.log_nonneg (show 1≤1+β^2 from le_add_of_nonneg_right (sq_nonneg _))
    unfold logSize at h₁ ⊢
    nlinarith only [h₁,h₀,mul_nonneg h₀ (sub_nonneg.2 h₁)]
  have hBase : (r^2*A)/(M*v) ≤ r^4*r^(16/25:ℝ) := by
    unfold M
    calc
      _ = r^5/(β^2*v) := by field_simp
      _ ≤ r^5/r^(9/25:ℝ) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact hv.trans (le_mul_of_one_le_left hvp.le (one_le_pow₀ hβ))
      _ = _ := by
        rw [← Real.rpow_natCast r 5,← Real.rpow_sub hr,← Real.rpow_natCast r 4,← Real.rpow_add hr]
        congr 1 ; norm_num
  have hN : r^(27/50:ℝ) ≤ Q^(1/9:ℝ)*earlyCutDecay A Z := by
    have hA' := Real.rpow_le_rpow_of_nonpos hAp hSpan (by norm_num : -(1/750:ℝ) ≤ 0)
    rw [← Real.rpow_mul hr.le,show -(7/20:ℝ)* -(1/750)=7/15000 by norm_num] at hA'
    have hZ' := Real.rpow_le_rpow_of_nonpos hZp hZmax (by norm_num : -(1/9:ℝ) ≤ 0)
    rw [Real.div_rpow (by positivity : 0≤Q) hr.le,Real.rpow_neg (by positivity : 0≤Q),
      Real.rpow_neg hr.le,div_inv_eq_mul] at hZ'
    have hZB : r^(1/9:ℝ) ≤ Q^(1/9:ℝ)*Z^(-(1/9:ℝ)) := by
      have hh := mul_le_mul_of_nonneg_left hZ' (show 0 ≤ Q^(1/9:ℝ) by positivity)
      rwa [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul] at hh
    calc
      _ ≤ r^(7/15000:ℝ)*r^(1/9:ℝ) := by
        rw [← Real.rpow_add hr]
        exact Real.rpow_le_rpow_of_exponent_ge hr hr₁ (by norm_num)
      _ ≤ A^(-(1/750:ℝ))*(Q^(1/9:ℝ)*Z^(-(1/9:ℝ))) := by gcongr
      _ = _ := by unfold earlyCutDecay; ring
  rw [Real.rpow_one] at hLogCoef
  calc
    _ ≤ (r^2*A)*(1024/(M*v))*((1+Real.log (1+β^2))*logSize n) := by rw [← mul_assoc]; gcongr
    _ = (c*logSize n)*((r^2*A)/(M*v)) := by unfold c; ring
    _ ≤ r^(-(1/10:ℝ))*(r^4*r^(16/25:ℝ)) := by
      exact mul_le_mul hLogCoef hBase (div_nonneg hR.le (by positivity)) (by positivity)
    _ = r^4*r^(27/50:ℝ) := by
      calc _ = r^4*(r^(-(1/10:ℝ))*r^(16/25:ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add hr,show -(1/10:ℝ)+16/25=27/50 by norm_num]
    _ ≤ _ := (mul_le_mul_of_nonneg_left hN (pow_nonneg hr.le _)).trans_eq (by ring)

end
end SKSharp.UpperFlank
