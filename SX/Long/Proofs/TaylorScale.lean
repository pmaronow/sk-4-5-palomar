module
public import SX.Long.Statements.TaylorBasic

namespace SKSharp.Long.Proofs

private theorem rpow_radius_five {n : ℕ} :
    ((n:ℝ)^(-(1/5:ℝ)))^5 = (n:ℝ)⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
  norm_num [Real.rpow_neg_one]

private theorem scale_core {r A M v Δ C : ℝ} (hr : 0 < r) (hA : 1 ≤ A)
    (hAmax : A ≤ r^(-(6/5:ℝ))) (hM : r^(-(3:ℝ))*A ≤ M)
    (hv : A^(-(501/500:ℝ)) ≤ v) (hC : 0 ≤ C) (hΔ : Δ ≤ C*M^(-(2/15:ℝ))) :
    r*A^(1/250:ℝ)*((1+Δ/v)/M) ≤ (1+C)*r^4*A^(-(1/100:ℝ)) := by
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hX := SKSharp.nearTaylorScale_price hr hA hAmax hM hv hC hΔ
  have hH : 0 ≤ r*A^(1/250:ℝ) := mul_nonneg hr.le (Real.rpow_nonneg hApos.le _)
  have h1 := mul_le_mul_of_nonneg_left hX hH
  have h2 : A^(1/250:ℝ)*A^(-(23/50:ℝ)) ≤ A^(-(1/100:ℝ)) := by
    rw [← Real.rpow_add hApos]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have h3 : r*A^(1/250:ℝ)*((1+C)*r^3*A^(-(23/50:ℝ))) =
      (1+C)*r^4*(A^(1/250:ℝ)*A^(-(23/50:ℝ))) := by ring
  have h4 : (1+C)*r^4*(A^(1/250:ℝ)*A^(-(23/50:ℝ))) ≤ (1+C)*r^4*A^(-(1/100:ℝ)) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg (by linarith) (pow_nonneg hr.le 4))
  linarith

private theorem scale_row (d : SKSharp.Long.Row) (t : ℝ)
    (ht : (d.R+2)*SKUpper.logSize d.D.N^d.R ≤ t) :
    d.H*((1+d.Δ/d.v)/d.M) + 1/(d.D.N:ℝ) ≤
      t*(SKUpper.pressureBudget d.D.N*d.A^(-(1/100:ℝ))) := by
  obtain ⟨hstart0, hstable0, _⟩ := d.geo.time
  have hvlow : d.A^(-(501/500:ℝ)) ≤ d.v := d.geo.scales.2.1
  have hN1 : 1 ≤ d.D.N := by rw [d.size]; omega
  have hn1 : (1:ℝ) ≤ (d.D.N:ℝ) := by exact_mod_cast hN1
  have hn0 : (0:ℝ) < (d.D.N:ℝ) := by linarith
  have hNne : (d.D.N:ℝ) ≠ 0 := hn0.ne'
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = (d.D.N:ℝ)^(-(1/5:ℝ)) := ⟨_, rfl⟩
  have hr0 : 0 < r := by
    subst hr; exact Real.rpow_pos_of_pos hn0 _
  have hr1 : r ≤ 1 := by
    subst hr; exact Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num)
  have hrS : SKUpper.hardStart d.D.N = r^2 := by
    subst hr; rfl
  have hPB : SKUpper.pressureBudget d.D.N = r^4 := by
    subst hr; rfl
  have hH : d.H = r*d.A^(1/250:ℝ) := by
    subst hr; rfl
  have hS : SKUpper.stableStart d.D.N = r^(5/6:ℝ) := by
    subst hr
    unfold SKUpper.stableStart
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hrN : r^5 = 1/(d.D.N:ℝ) := by
    subst hr
    rw [rpow_radius_five, one_div]
  have hstart : r^2 ≤ d.D.ρ := by rw [← hrS]; exact hstart0
  have hstable : d.D.ρ ≤ r^(5/6:ℝ) := by rw [← hS]; exact hstable0
  have hρ0 : 0 < d.D.ρ := d.ht.1
  have hdef : d.A * r^2 = d.D.ρ := by
    show d.D.ρ / SKUpper.hardStart d.D.N * r^2 = d.D.ρ
    rw [hrS]
    exact div_mul_cancel₀ _ (pow_ne_zero 2 hr0.ne')
  have hA1 : 1 ≤ d.A := by
    show 1 ≤ d.D.ρ / SKUpper.hardStart d.D.N
    rw [one_le_div (by rw [hrS]; exact pow_pos hr0 2)]
    exact hstart0
  have hApos : 0 < d.A := lt_of_lt_of_le zero_lt_one hA1
  have hAmax : d.A ≤ r^(-(6/5:ℝ)) := by
    have h1 : d.A * r^2 ≤ r^(-(6/5:ℝ)) * r^2 := by
      rw [hdef, ← Real.rpow_natCast, ← Real.rpow_add hr0]
      refine hstable.trans ?_
      apply Real.rpow_le_rpow_of_exponent_ge hr0 hr1
      norm_num
    exact le_of_mul_le_mul_right h1 (pow_pos hr0 2)
  have hβ1 : 1 ≤ d.D.β^2 := by
    rw [d.hDB]; exact one_le_pow₀ d.hβ.le
  have hMeq : r^(-(3:ℝ))*d.A = (d.D.N:ℝ)*d.D.ρ := by
    have hNr : (d.D.N:ℝ)*r^5 = 1 := by rw [hrN, mul_one_div_cancel hNne]
    have h3 : r^(-(3:ℝ)) = (r^3)⁻¹ := by
      rw [Real.rpow_neg hr0.le]; norm_num
    have h5 : (r^3)⁻¹ = (d.D.N:ℝ)*r^2 :=
      inv_eq_of_mul_eq_one_right (by linear_combination hNr)
    rw [h3, h5, ← hdef]
    ring
  have hM : r^(-(3:ℝ))*d.A ≤ d.M := by
    rw [hMeq]
    show (d.D.N:ℝ)*d.D.ρ ≤ (d.D.N:ℝ)*(d.D.β^2*d.D.ρ)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hρ0.le hβ1) hn0.le
  have hL : 1 ≤ SKUpper.logSize d.D.N := by
    unfold SKUpper.logSize
    have := Real.log_nonneg (show (1:ℝ) ≤ 2 + (d.D.N:ℝ) by linarith)
    linarith
  have hLR : 1 ≤ SKUpper.logSize d.D.N ^ d.R := Real.one_le_rpow hL (by linarith [d.hR])
  have hC : 0 ≤ d.R * SKUpper.logSize d.D.N ^ d.R :=
    mul_nonneg (by linarith [d.hR]) (by linarith)
  have core := scale_core hr0 hA1 hAmax hM hvlow hC d.widthBound
  have hq : 0 ≤ r^4*d.A^(-(1/100:ℝ)) :=
    mul_nonneg (pow_nonneg hr0.le 4) (Real.rpow_nonneg hApos.le _)
  have hR5 : r^5 ≤ r^4*d.A^(-(1/100:ℝ)) := by
    have hrA : r ≤ d.A^(-(1/100:ℝ)) := by
      have h1 : (r^(-(6/5:ℝ)))^(-(1/100:ℝ)) ≤ d.A^(-(1/100:ℝ)) :=
        Real.rpow_le_rpow_of_nonpos hApos hAmax (by norm_num)
      have h2 : (r^(-(6/5:ℝ)))^(-(1/100:ℝ)) = r^(3/250:ℝ) := by
        rw [← Real.rpow_mul hr0.le]; norm_num
      have h3 : r ≤ r^(3/250:ℝ) := by
        have := Real.rpow_le_rpow_of_exponent_ge hr0 hr1 (by norm_num : (3/250:ℝ) ≤ 1)
        rwa [Real.rpow_one] at this
      rw [h2] at h1
      exact h3.trans h1
    calc r^5 = r^4*r := by ring
      _ ≤ r^4*d.A^(-(1/100:ℝ)) := mul_le_mul_of_nonneg_left hrA (pow_nonneg hr0.le 4)
  have hexp : (d.R+2)*SKUpper.logSize d.D.N^d.R =
      d.R*SKUpper.logSize d.D.N^d.R + 2*SKUpper.logSize d.D.N^d.R := by ring
  have hct : 2 + d.R*SKUpper.logSize d.D.N^d.R ≤ t := by
    linarith [ht, hexp, hLR]
  have hkey : (1+d.R*SKUpper.logSize d.D.N^d.R)*r^4*d.A^(-(1/100:ℝ)) + r^4*d.A^(-(1/100:ℝ)) ≤
      t*(r^4*d.A^(-(1/100:ℝ))) := by
    have := mul_le_mul_of_nonneg_right hct hq
    linarith
  rw [hH, hPB, ← hrN]
  linarith [core, hR5, hkey]

public theorem TaylorScale : SKSharp.Long.Taylor.ScaleStatement := by
  intro β _hβ K R hR
  refine ⟨R + 2, R, by linarith, by linarith, Filter.Eventually.of_forall ?_⟩
  intro n d _ _ hdR hdN t ht _
  have ht' : (d.R+2)*SKUpper.logSize d.D.N^d.R ≤ t := by
    rw [hdR, hdN]; exact ht
  exact scale_row d t ht'

end SKSharp.Long.Proofs
