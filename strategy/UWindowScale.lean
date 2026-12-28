module
public import UWindowChain
public import LowerBudgetScale

@[expose] public section

open SKUpper

namespace SKSharp.UpperFlank
noncomputable section

def width (r A : ℝ) : ℝ := r*A^(89/100:ℝ)
def fineDensity (A v : ℝ) : ℝ := 4*A^(51/50:ℝ)*Real.sqrt v
def flankFactor (A v : ℝ) : ℝ := A^(51/50:ℝ)*v
def tailFactor (A v : ℝ) : ℝ := v^(-(3:ℝ))+A^(13/25:ℝ)

theorem physical_clockMass {D : Trial} {n : ℕ} (hn : 0 < n) (hN : D.N = n) :
    clockMass D.N D.β D.ρ = D.β^2*(D.ρ/hardStart n)/(radius n)^3 := by
  have hr := radius_pos hn
  have he : hardStart n = (radius n)^2 := rfl
  unfold clockMass fieldSpeed
  rw [hN,he]
  have hn' : (n:ℝ) = ((radius n)^5)⁻¹ := by rw [radius_five,inv_inv]
  rw [hn']
  field_simp

theorem scale_products {A v : ℝ} (hA : 1 ≤ A)
    (hv : A^(-(501/500:ℝ)) ≤ v) (hv₁ : v ≤ 1) :
    fineDensity A v * (flankFactor A v)^2 * tailFactor A v ≤ 8*A^(367/100:ℝ) ∧
    fineDensity A v * flankFactor A v / v^2 ≤ 4*A^(367/100:ℝ) := by
  have hA₀ := zero_lt_one.trans_le hA
  have hv₀ := (Real.rpow_pos_of_pos hA₀ _).trans_le hv
  have hinv : v^(-(1/2:ℝ)) ≤ A^(501/1000:ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hA₀ _) hv (by norm_num)).trans_eq ?_
    rw [← Real.rpow_mul hA₀.le]
    norm_num
  have hP : v^(5/2:ℝ) ≤ 1 := Real.rpow_le_one hv₀.le hv₁ (by norm_num)
  have h1 : A^(153/50:ℝ)*v^(-(1/2:ℝ)) ≤ A^(367/100:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hA₀.le _)).trans ?_
    rw [← Real.rpow_add hA₀]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have h2 : A^(179/50:ℝ)*v^(5/2:ℝ) ≤ A^(367/100:ℝ) :=
    (mul_le_of_le_one_right (Real.rpow_nonneg hA₀.le _) hP).trans
      (Real.rpow_le_rpow_of_exponent_le hA (by norm_num))
  have h3 : A^(51/25:ℝ)*v^(-(1/2:ℝ)) ≤ A^(367/100:ℝ) := by
    refine (mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hA₀.le _)).trans ?_
    rw [← Real.rpow_add hA₀]
    exact Real.rpow_le_rpow_of_exponent_le hA (by norm_num)
  have hv2 : v^2 = v^(2:ℝ) := (Real.rpow_natCast v 2).symm
  have hExpand : fineDensity A v*(flankFactor A v)^2*tailFactor A v =
      4*(A^(153/50:ℝ)*v^(-(1/2:ℝ))+A^(179/50:ℝ)*v^(5/2:ℝ)) := by
    unfold fineDensity flankFactor tailFactor
    rw [Real.sqrt_eq_rpow,mul_pow,← Real.rpow_mul_natCast hA₀.le,hv2]
    have heA : A^(51/50:ℝ)*A^((51/50:ℝ)*(2:ℕ)) = A^(153/50:ℝ) := by
      rw [← Real.rpow_add hA₀]
      norm_num
    have heA' : A^(153/50:ℝ)*A^(13/25:ℝ) = A^(179/50:ℝ) := by
      rw [← Real.rpow_add hA₀]
      norm_num
    have heV : v^(1/2:ℝ)*v^(2:ℝ) = v^(5/2:ℝ) := by
      rw [← Real.rpow_add hv₀]
      norm_num
    have heV' : v^(5/2:ℝ)*v^(-(3:ℝ)) = v^(-(1/2:ℝ)) := by
      rw [← Real.rpow_add hv₀]
      norm_num
    calc
      _ = 4*((A^(51/50:ℝ)*A^((51/50:ℝ)*(2:ℕ)))*(v^(1/2:ℝ)*v^(2:ℝ)))*
        (v^(-(3:ℝ))+A^(13/25:ℝ)) := by ac_rfl
      _ = _ := by
        rw [heA,heV]
        calc
          _ = 4*(A^(153/50:ℝ)*(v^(5/2:ℝ)*v^(-(3:ℝ)))+
              (A^(153/50:ℝ)*A^(13/25:ℝ))*v^(5/2:ℝ)) := by ring
          _ = _ := by rw [heV',heA']
  have hExpand' : fineDensity A v*flankFactor A v/v^2 =
      4*(A^(51/25:ℝ)*v^(-(1/2:ℝ))) := by
    unfold fineDensity flankFactor
    rw [Real.sqrt_eq_rpow,hv2]
    calc
      _ = 4*((A^(51/50:ℝ)*A^(51/50:ℝ))*((v^(1/2:ℝ)*v^(1:ℝ))/v^(2:ℝ))) := by
        rw [Real.rpow_one]
        ring
      _ = _ := by
        rw [← Real.rpow_add hA₀,← Real.rpow_add hv₀,← Real.rpow_sub hv₀]
        norm_num
  rw [hExpand,hExpand']
  exact ⟨by linarith only [h1,h2],by linarith only [h3]⟩

theorem clock_width_cube {D : Trial} {n : ℕ} (hn : 0 < n) (hN : D.N = n)
    (hA : 0 < D.ρ/hardStart n) :
    clockMass D.N D.β D.ρ * (width (radius n) (D.ρ/hardStart n))^3 =
      D.β^2*(D.ρ/hardStart n)^(367/100:ℝ) := by
  let A := D.ρ/hardStart n
  have h₀ := radius_pos hn
  rw [physical_clockMass hn hN]
  change D.β^2*A / radius n^3 * width (radius n) A^3 = D.β^2*A^(367/100:ℝ)
  unfold width
  rw [mul_pow,← Real.rpow_mul_natCast hA.le]
  have h : A*A^((89/100:ℝ)*↑(3:ℕ)) = A^(367/100:ℝ) := by
    nth_rw 1 [← Real.rpow_one A]
    rw [← Real.rpow_add hA]
    norm_num
    rfl
  rw [← h,mul_div_assoc]
  field_simp
  rfl

end
end SKSharp.UpperFlank
